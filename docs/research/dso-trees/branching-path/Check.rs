type Int = i128;

struct Tree(Vec<Vec<usize>>);

impl Tree {
    fn append(&mut self, v: usize) -> usize {
        let u = self.0.len();
        self.0[v].push(u);
        self.0.push(vec![v]);
        u
    }

    fn weight(&self, u: usize, v: usize) -> Int {
        let a = self.0[u].len() as Int;
        let b = self.0[v].len() as Int;
        let top = 450*(a*a+b*b);
        let bottom = (a+b).pow(2);
        assert_eq!(top%bottom,0);
        top/bottom
    }

    // Only used on a leaf center and its two arms, before any modular reduction.
    fn subtree(&self, v: usize, parent: usize) -> (Int,Int) {
        let (mut value,mut spare) = (50,1);
        for &u in &self.0[v] {
            if u==parent { continue; }
            let (sub,free) = self.subtree(u,v);
            value = value*sub - self.weight(v,u)*spare*free;
            spare *= sub;
        }
        (value,spare)
    }

    fn local(&self, v:usize, order:usize, p:Int, modulus:Int) -> (Int,Int,usize) {
        let mut value = 50;
        let mut spare = 1;
        let mut exponents = 0;
        for &x in &self.0[v] {
            if x<order {continue;}
            let (full,free) = self.subtree(x,v);
            let mut normalized = full;
            while normalized%p==0 {
                normalized/=p;
                exponents+=1;
            }
            value = value*full - self.weight(x,v)*spare*free;
            spare *= full;
        }
        let shift = if p==5 || (p==3 && v>0 && v+1<order) {1} else {0};
        let factor = p.pow(exponents as u32);
        assert_eq!(value%(factor*p.pow(shift)),0);
        assert_eq!(spare%factor,0);
        let diag = value/(factor*p.pow(shift));
        if p==3 && shift==1 {assert_ne!(diag%3,0);}
        (diag.rem_euclid(modulus),(spare/factor).rem_euclid(modulus),shift as usize)
    }

    fn determinant(&self, order:usize, p:Int, modulus:Int) -> Int {
        let (mut previous,mut free,mut shift) = self.local(0,order,p,modulus);
        let mut prefix = 1;
        for v in 1..order {
            let (diag,spare,next_shift) = self.local(v,order,p,modulus);
            let w = self.weight(v-1,v);
            let factor = p.pow((shift+next_shift) as u32);
            assert_eq!(w%factor,0);
            let next = (diag*previous-(w/factor)*spare*free*prefix).rem_euclid(modulus);
            (prefix,previous,free,shift)=(previous,next,spare,next_shift);
        }
        previous
    }
}

fn unit(mut x:Int,p:Int) -> Int {
    while x%p==0 {x/=p;}
    x
}

fn power(mut a:Int,mut k:usize,m:Int) -> Int {
    let mut result=1;
    while k>0 {
        if k%2==1 {result=result*a%m;}
        a=a*a%m;
        k/=2;
    }
    result
}

fn compare(n:usize, seed:usize, p:Int, modulus:Int) {
    let order = 2*n-1;
    let mut t = Tree(vec![vec![]]);
    for i in 1..order { t.append(i-1); }
    let mut q=0;
    for v in 0..order {
        while t.0[v].len()<3 {
            let x=t.append(v);
            for j in 0..2 {
                let length=2+(seed+v+2*j+x)%4;
                q+=length-1;
                let mut u=x;
                for _ in 0..length {u=t.append(u);}
            }
        }
    }
    let value=t.determinant(order,p,modulus);
    let j=order-2;
    let (mut a,mut b)=(85_i128,4799_i128);
    for _ in 0..2*n-4 {
        (a,b)=(b,(65*b-484*a).rem_euclid(modulus));
    }
    let f=(85*b-726*a).rem_euclid(modulus);
    let k=2*n+1;
    let scale = |x:Int,e:usize| power(unit(x,p),e,modulus);
    let lhs=value*scale(10,q)%modulus*scale(125,k)%modulus*scale(220,j)%modulus*scale(110,2)%modulus;
    let rhs=f*scale(50,t.0.len())%modulus*scale(9,q)%modulus*scale(99,k)%modulus*scale(3,j)%modulus;
    assert_eq!(lhs,rhs,"n={n},p={p},seed={seed}");
}

fn main() {
    let mut checks=0;
    for n in (2..=100).chain([115,132,2140,41290]) {
        for seed in 0..3 {
            for (p,m) in [(3,27),(5,3125),(19,361),(29,841)] {
                compare(n,seed,p,m);
                checks+=1;
            }
        }
    }
    println!("{checks} weighted-tree checks");
}
