type Int = i128;

#[derive(Clone)]
struct Tree(Vec<Vec<usize>>);
impl Tree {
    fn empty(size:usize) -> Self { Self(vec![Vec::new();size]) }
    fn edge(&mut self, a:usize, b:usize) {
        self.0[a].push(b);
        self.0[b].push(a);
    }
    fn append(&mut self, a:usize) -> usize {
        let b=self.0.len();
        self.0.push(Vec::new());
        self.edge(a,b);
        b
    }
    fn arm(&mut self, mut a:usize, length:usize) {
        for _ in 0..length { a=self.append(a); }
    }
    fn determinant(&self, v:usize, parent:usize, modulus:Int) -> (Int, Int) {
        let mut full=100;
        let mut spare=1;
        for &u in &self.0[v] {
            if u==parent { continue; }
            let (sub,free)=self.determinant(u,v,modulus);
            let a=self.0[u].len() as Int;
            let b=self.0[v].len() as Int;
            let sq=(a+b).pow(2);
            let numer=1800*(a*a+b*b);
            assert_eq!(numer%sq,0);
            let w=numer/sq;
            full=(mul(full,sub,modulus)-mul(mul(w,spare,modulus),free,modulus)).rem_euclid(modulus);
            spare=mul(spare,sub,modulus);
        }
        (full,spare)
    }
    fn layer(&self, v:usize, parent:usize, b:&[usize], a:&[usize]) -> ((usize,Int),(usize,Int)) {
        let cost=if b[v]>0 {3} else if a[v]>0 {1} else {0};
        let unit=if b[v]>0 {-13*b[v] as Int} else if a[v]>0 {a[v] as Int} else {1};
        let mut open=(0,1);
        let mut total=(cost,unit);
        for &u in &self.0[v] {
            if u==parent { continue; }
            let (sub,spare)=self.layer(u,v,b,a);
            let independent=(total.0+sub.0,total.1*sub.1%5);
            let joined=(open.0+spare.0+2,-open.1*spare.1%5);
            total=match independent.0.cmp(&joined.0) {
                std::cmp::Ordering::Less=>joined,
                std::cmp::Ordering::Greater=>independent,
                std::cmp::Ordering::Equal=>(independent.0,(independent.1+joined.1)%5),
            };
            open=(open.0+sub.0,open.1*sub.1%5);
        }
        (total,open)
    }
}

fn mul(a:Int,b:Int,m:Int)->Int { (a*b).rem_euclid(m) }
fn power(mut a:Int,mut n:usize,m:Int)->Int {
    let mut b=1;
    while n>0 { if n%2==1 { b=mul(b,a,m); } a=mul(a,a,m);n/=2; }
    b
}
fn inv(mut a:Int)->Int { a=a.rem_euclid(5);power(a,3,5) }

fn main() {
    let mut cases=0;
    let mut distinct=0;
    let mut cancellations=0;
    for r in 4..=17 {
        for seed in 0..17 {
            let mut k=Tree::empty(r);
            k.edge(0,1);
            for u in 2..r {
                let possibilities:Vec<_>=(0..u).filter(|&i|k.0[i].len()<3).collect();
                let i=possibilities[(seed*seed+u*u+seed*u)%possibilities.len()];
                k.edge(i,u);
            }
            for mode in 0..5 {
                let mut g=k.clone();
                let mut b=vec![0;r];
                let mut a=vec![0;r];
                let mut q=0;
                for i in 0..r {
                    let slots=3-k.0[i].len();
                    b[i]=if mode==0 { slots.min(1) } else { (mode+i+seed)%(slots+1) };
                    a[i]=slots-b[i];
                    for _ in 0..a[i] { g.append(i); }
                    for j in 0..b[i] {
                        let length=2+(i+j+seed)%3;
                        g.arm(i,length);
                        q+=length-1;
                    }
                }
                let (layer,_)=k.layer(0,usize::MAX,&b,&a);
                let (w,residue)=layer;
                let n=g.0.len();
                let order=2*n-w-q;
                if order>=26 { continue; }
                let scale=5_i128.pow(order as u32);
                let got=g.determinant(0,usize::MAX,5*scale).0;
                let expected=power(4,n,5)*residue*power(inv(16),r,5)*power(9*inv(2),q,5);
                assert_eq!(got%scale,0);
                assert_eq!(got/scale,expected.rem_euclid(5));
                cases+=1;
                if k.0.iter().any(|vs|vs.len()==3) { distinct+=1; }
                if residue%5==0 { cancellations+=1; }
            }
        }
    }
    println!("Weighted-tree checks {cases}; branched {distinct}; minimum-layer cancellations {cancellations}");
}
