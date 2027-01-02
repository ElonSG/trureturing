type Int=i128;

#[derive(Clone)]
struct Tree(Vec<Vec<usize>>);

impl Tree {
    fn new() -> Self {Self(vec![vec![]])}

    fn append(&mut self,v:usize) -> usize {
        let u=self.0.len();
        self.0[v].push(u);
        self.0.push(vec![v]);
        u
    }

    fn weight(&self, u:usize,v:usize) -> Int {
        let a=self.0[u].len() as Int;
        let b=self.0[v].len() as Int;
        let num=450*(a*a+b*b);
        let den=(a+b).pow(2);
        assert_eq!(num%den,0);
        num/den
    }

    fn local(&self,v:usize,parent:usize,x:Int,m:Int) -> (Int,Int) {
        let mut full=x;
        let mut free=1;
        for &u in &self.0[v] {
            if u==parent {continue;}
            let (s,t)=self.local(u,v,x,m);
            full=(full*s-self.weight(u,v)*free*t).rem_euclid(m);
            free=free*s%m;
        }
        (full,free)
    }

    fn determinant(&self,n:usize,x:Int) -> (usize,Int) {
        let mut local=vec![(0,0,0);n];
        let mut exponent=0;
        for v in 0..n {
            let m=3_i128.pow(35);
            let mut full=x;
            let mut free=1;
            for &u in &self.0[v] {
                if u<n {continue;}
                let (s,t)=self.local(u,v,x,m);
                full=(full*s-self.weight(u,v)*free*t).rem_euclid(m);
                free=free*s%m;
            }
            assert_ne!(full,0);
            assert_ne!(free,0);
            let mut a=0;
            let mut b=0;
            while full%3==0 {full/=3; a+=1;}
            while free%3==0 {free/=3; b+=1;}
            assert!(a>=b && a-b<=2);
            local[v]=(full%3,free%3,a-b);
            exponent+=a;
        }
        let mut states=vec![(0,0);n];
        // Parent indices are smaller in the constructed trees.
        for v in (0..n).rev() {
            let (mut full,mut spare,shift)=local[v];
            for &u in &self.0[v] {
                if u<=v || u>=n {continue;}
                let (s,t)=states[u];
                let w=self.weight(u,v);
                let divisor=3_i128.pow(shift+local[u].2);
                assert_eq!(w%divisor,0);
                full=(full*s-w/divisor*spare*t).rem_euclid(3);
                spare=spare*s%3;
            }
            states[v]=(full,spare);
        }
        (exponent as usize,states[0].0)
    }
}

fn check(h:&Tree, lengths:&[Vec<usize>],j:usize) -> (usize,Int,usize) {
    let mut t=h.clone();
    let mut exponent=0;
    let mut parity=0;
    let mut residue=1;
    let mut mature=vec![false;h.0.len()];
    for (v,arms) in lengths.iter().enumerate() {
        assert_eq!(arms.len()+h.0[v].len(),3);
        let mut short=0;
        for &l in arms {
            assert!(l>=2);
            let mut u=v;
            for _ in 0..l {u=t.append(u);}
            exponent+=(2*(l-1)).min(2*j+1);
            if l>j+1 {residue=residue*2%3;} else {short+=1;}
        }
        match arms.as_slice() {
            [a,b] => {
                assert!(a<b);
                if *a<=j+1 && j+1<=*b {parity+=1;}
                if *b<=j {exponent+=2;mature[v]=true;}
                else if *b==j+1 {exponent+=1;}
                else if short==1 {residue=residue*2%3;}
            }
            [l] => {if *l>j+1 {parity+=1;}}
            [] => (),
            _ => unreachable!(),
        }
    }
    for v in 0..h.0.len() {
        if h.0[v].len()==1 {continue;}
        let d=1+Int::from(lengths[v].iter().any(|&l|l<=j+1))-
            h.0[v].iter().filter(|&&u|mature[u]).count() as Int;
        residue=(residue*d).rem_euclid(3);
    }
    if t.0.len()%2==1 {residue=(-residue).rem_euclid(3);}
    let x=5*(10+3_i128.pow((2*j+1) as u32));
    let (order,actual)=t.determinant(h.0.len(),x);
    assert_eq!(order,exponent);
    assert_eq!(actual,residue);
    assert_eq!(order%2,parity%2);
    (order,actual,t.0.len())
}

fn example(replace:bool) {
    let r=8629;
    let mut h=Tree::new();
    for v in 1..r {h.append(v-1);}
    for v in 0..r {
        while h.0[v].len()<3 {h.append(v);}
    }
    let mut lengths=vec![vec![];h.0.len()];
    for v in r..h.0.len() {
        let u=h.0[v][0];
        lengths[v]=match u {
            0 if v==r=>vec![2,3],
            0=>vec![2,4],
            1=>vec![6,8],
            2|4=>vec![5,7],
            _=>if replace {vec![5,10]} else {vec![5,6]},
        };
    }
    for j in 1..=5 {
        let (order,residue,size)=check(&h,&lengths,j);
        println!("N=4315, replacement={replace}, j={j}, vertices={size}, exponent={order}, unit residue={residue}");
        if j==5 {assert_eq!(order, 163971);assert_ne!(residue,0);}
    }
}

fn main() {
    example(false);
    example(true);
    let mut checks=0;
    let mut units=0;
    let mut excluded=0;
    for n in 3..=39 {
        for seed in 0..19 {
            let mut h=Tree::new();
            for v in 1..n {
                let queue:Vec<_>=(0..v).filter(|&u|h.0[u].len()<3).collect();
                h.append(queue[(seed*seed+v*v+seed*v)%queue.len()]);
            }
            let lengths:Vec<_>=(0..n).map(|v| {
                let l=2+(seed+v*v+v*seed)%8;
                match h.0[v].len() {
                    1=>vec![l,l+1+(seed*seed+v)%4],
                    2=>vec![l],
                    3=>vec![],
                    _=>unreachable!(),
                }
            }).collect();
            for j in 1..=7 {
                let (e,u,_)=check(&h,&lengths,j);
                checks+=1;
                if u!=0 {units+=1;if e%2==1 {excluded+=1;}}
            }
        }
    }
    println!("Checks {checks}; units {units}; odd exponents with unit residue {excluded}");
}
