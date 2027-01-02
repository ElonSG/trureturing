type Int = i128;
#[derive(Default)]
struct Tree {
    nbr: Vec<Vec<usize>>,
}

impl Tree {
    fn add(&mut self) -> usize {
        self.nbr.push(Vec::new());
        self.nbr.len() - 1
    }
    fn join(&mut self, v: usize, w: usize) {
        self.nbr[v].push(w);
        self.nbr[w].push(v);
    }
    fn arm(&mut self, v: usize, length: usize) {
        let mut v = v;
        for _ in 0..length {
            let w = self.add();
            self.join(v, w);
            v = w;
        }
    }
    fn path(lengths: &[usize]) -> Self {
        let mut tree = Self::default();
        for _ in lengths {
            tree.add();
        }
        for j in 1..lengths.len() {
            tree.join(j - 1, j);
        }
        for (j, &n) in lengths.iter().enumerate() {
            tree.arm(j, n);
        }
        tree.arm(0, 1);
        tree.arm(lengths.len() - 1, 1);
        tree
    }
    fn weight(&self, x: usize, y: usize, p: Int) -> Int {
        let a = self.nbr[x].len() as Int;
        let b = self.nbr[y].len() as Int;
        let mut num = 18 * (a*a + b*b);
        let mut den = (a+b).pow(2);
        while den % 3 == 0 && num % 3 == 0 {
            den /= 3;
            num /= 3;
        }
        mul(num, inv(den,p), p)
    }
    fn evaluate(&self, x: usize, prev: usize, arg: Int, diagonal: Int, p: Int) -> (Int, Int) {
        let mut full = arg - diagonal;
        let mut free = 1;
        for &y in &self.nbr[x] {
            if y == prev { continue; }
            let (sub, spare) = self.evaluate(y, x, arg, 0, p);
            let cost = mul(mul(free, self.weight(x,y,p), p), spare, p);
            full = (mul(full, sub, p) - cost).rem_euclid(p);
            free = mul(free, sub, p);
        }
        (full, free)
    }
    fn three(&self, r: usize, n: usize) {
        let order = r*(2*n+1);
        let modulus = 3_i128.pow((order+2) as u32);
        let z = if n == 1 { 1 } else { 19 };
        let v = 1-9_i128.pow(n as u32)*z;
        let arg = (1+9*v).rem_euclid(modulus);
        let y = mul(mul(arg,arg,modulus),inv(v,modulus),modulus);
        let mut free = vec![1;self.nbr.len()];
        let mut full = vec![1;self.nbr.len()];
        let mut stack = vec![(0,usize::MAX,false)];
        let mut order_vertices = Vec::new();
        while let Some((x,prev,visited)) = stack.pop() {
            if visited {
                order_vertices.push((x,prev));
                continue;
            }
            stack.push((x,prev,true));
            for &u in &self.nbr[x] {
                if u != prev { stack.push((u,x,false)); }
            }
        }
        let inverse_y = inv(y,modulus);
        for (x,prev) in order_vertices {
            for &u in &self.nbr[x] {
                if u == prev { continue; }
                let weight = mul(self.weight(x,u,modulus),inverse_y,modulus);
                let penalty = mul(mul(free[x],weight,modulus),free[u],modulus);
                full[x] = (mul(full[x],full[u],modulus)-penalty).rem_euclid(modulus);
                free[x] = mul(free[x],full[u],modulus);
            }
        }
        assert_eq!(full[0]%pow3(order+1),0);
        assert_ne!(full[0]%pow3(order+2),0);
    }
}

fn pow3(n: usize) -> Int { 3_i128.pow(n as u32) }
fn mul(a: Int, b: Int, p: Int) -> Int { (a*b).rem_euclid(p) }
fn inv(a: Int, p: Int) -> Int {
    let (mut x,mut y)=(a.rem_euclid(p),p);
    let (mut u,mut v)=(1,0);
    while y!=0 {
        let q=x/y;
        (x,y)=(y,x-q*y);
        (u,v)=(v,u-q*v);
    }
    assert_eq!(x,1);
    u.rem_euclid(p)
}

fn main() {
    let mut triple = 0;
    for r in (2..=11).filter(|r| r%3==2) {
        for n in 1..=8 {
            if r*(2*n+1) > 36 { continue; }
            let graph = Tree::path(&vec![n+1;r]);
            graph.three(r,n);
            triple += 1;
        }
    }
    let mut symmetric=0;
    for h in 2..=9 {
        for phase in 0..7 {
            let first:Vec<usize> = (0..h).map(|j| 2+(phase+3*j)%7).collect();
            let lengths:Vec<usize> = first.iter().chain(first.iter().rev()).copied().collect();
            let graph=Tree::path(&lengths);
            let p=1_000_003;
            let root=h-1;
            for arg in 0..=15 {
                let whole=graph.evaluate(0,usize::MAX,arg,0,p).0;
                let plus=graph.evaluate(root,h,arg,3,p).0;
                let minus=graph.evaluate(root,h,arg,-3,p).0;
                assert_eq!(whole,mul(plus,minus,p));
            }
            let post_order=first.iter().sum::<usize>()+h-1;
            let remaining=graph.nbr[root].iter().filter(|&&v| v!=h && v!=0).count();
            assert!(post_order>=3 && remaining>0);
            let cut_weight = graph.weight(0,*graph.nbr[0].last().unwrap(),p);
            assert_eq!(mul(4,cut_weight,p),45);
            symmetric+=1;
        }
    }
    println!("Ternary order: {triple}; mirror block identities: {symmetric}");
}
