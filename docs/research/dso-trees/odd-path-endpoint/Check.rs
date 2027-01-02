type Int = i128;
#[derive(Clone)]
struct Tree(Vec<Vec<usize>>);

impl Tree {
    fn append(&mut self, v:usize) -> usize {
        let u=self.0.len();
        self.0[v].push(u);
        self.0.push(vec![v]);
        u
    }

    fn weight(&self, v:usize, u:usize) -> Int {
        let a=self.0[v].len() as Int;
        let b=self.0[u].len() as Int;
        let num=450*(a*a+b*b);
        let den=(a+b).pow(2);
        assert_eq!(num%den,0);
        num/den
    }

    // This recurrence reads only the edge table and the degrees of its endpoints.
    fn local(&self,v:usize,parent:usize,x:Int,modulus:Int) -> (Int,Int) {
        let mut total=x;
        let mut free=1;
        for &u in &self.0[v] {
            if u==parent {continue;}
            let (sub,spare)=self.local(u,v,x,modulus);
            total=(total*sub-self.weight(u,v)*free*spare).rem_euclid(modulus);
            free=free*sub%modulus;
        }
        (total,free)
    }

    fn determinant(&self, n:usize, x:Int, shifts:&[u32]) -> Int {
        let mut prefix=1;
        let mut previous=1;
        let mut free=1;
        let mut previous_shift=0;
        let modulus=3_i128.pow(30);
        for v in 0..n {
            let mut a=x;
            let mut b=1;
            let mut local_shift=0;
            for &u in &self.0[v] {
                if u<n {continue;}
                let (sub,spare)=self.local(u,v,x,modulus);
                let mut t=sub;
                assert_ne!(t,0);
                while t%3==0 {t/=3;local_shift+=1;}
                a=(a*sub-self.weight(u,v)*b*spare).rem_euclid(modulus);
                b=b*sub%modulus;
            }
            let p=3_i128.pow(local_shift);
            assert_eq!(a%(p*3_i128.pow(shifts[v])),0);
            assert_eq!(b%p,0);
            a/=p*3_i128.pow(shifts[v]);
            b/=p;
            let w=if v==0 {0} else {
                let w=self.weight(v,v-1);
                let f=3_i128.pow(shifts[v]+previous_shift);
                assert_eq!(w%f,0);
                w/f
            };
            let next=(a*previous-w*free*b*prefix).rem_euclid(3);
            (prefix,previous,free,previous_shift)=(previous,next,b%3,shifts[v]);
        }
        previous
    }
}

fn check(n:usize, seed:usize, j:usize, z:Int, fixture:usize) -> bool {
    let mut tree=Tree(vec![vec![]]);
    for u in 1..n {tree.append(u-1);}
    let mut shifts=vec![0;n];
    let mut essential=vec![0;n];
    let mut predicted=1;
    let mut count_marked=0;
    let mut special=false;
    let mut leaf_val=0;
    for u in 0..n {
        let mut mature=0;
        let mut arms=0;
        let mut immediate=0;
        while tree.0[u].len()<3 {
            let v=tree.append(u);
            let mut a=2+(seed + v/2 + u*u + arms)%4;
            let mut b=a+1+(seed*seed + v + u*u + arms)%3;
            if fixture==1 || fixture==2 {
                (a,b) = if u==0 || u+1==n {
                    if arms==0 {(2,3)} else {(2,4)}
                } else if fixture==1 {(2,3)} else {(5,6)};
            }
            if fixture==3 {
                (a,b) = if u==0 {
                    if arms==0 {(2,3)} else {(2,4)}
                } else if u==2 || u==4 {(5,7)} else if u==1 {(6,8)} else {(5,6)};
            }
            arms+=1;
            for l in [a,b] {
                let mut t=v;
                for _ in 0..l {t=tree.append(t);}
                if l>j+1 {predicted=predicted*2*z%3;}
                leaf_val+=2*(l-1).min(j)+usize::from(l>j+1);
            }
            if b<=j {
                mature+=1;
                leaf_val+=2;
            } else if b==j+1 {
                immediate+=1;
                predicted=predicted*z%3;
                leaf_val+=1;
            } else if a<=j+1 { predicted=predicted*2%3; }
        }
        if mature==1 {
            shifts[u]=1;
            count_marked+=1;
            special|=immediate==1;
            essential[u]=z-1-if immediate==1 {z} else {0};
        } else {essential[u]=1-mature;}
    }
    let mut last=1;
    let mut current=1;
    for i in 0..n {
        let next=(essential[i]*current-if i>0 && shifts[i]==1 && shifts[i-1]==1 {last} else {0}).rem_euclid(3);
        (last,current)=(current,next);
    }
    let x=5*(10+3_i128.pow((2*j+1) as u32)*z);
    if tree.0.len()%2==1 {predicted=-predicted;}
    let expected=(predicted*current).rem_euclid(3);
    let got=tree.determinant(n,x,&shifts);
    assert_eq!(got,expected,"n={n},seed={seed},j={j},z={z}");
    if j==3 && !special && count_marked%2==1 && z==1 {assert_eq!(got,0);}
    if j<3 && leaf_val%2==1 {assert_ne!(got,0);}
    special
}

fn main() {
    let mut total=0;
    let mut special=0;
    for n in (3..=61).step_by(2).chain([4279,8629]) {
        for seed in 0..11 {
            for j in 1..=3 {
                for z in [1,2] {
                    if check(n,seed,j,z,0) {special+=1;}
                    total+=1;
                }
            }
        }
    }
    println!("weighted-tree checks {total}; exceptional endpoint cases {special}");
    for n in [3,5,7,4279] {
        for z in [1,2] {
            for fixture in [1,2] {assert!(check(n,0,3,z,fixture));}
        }
    }
    println!("16 boundary checks on full or singleton special runs");
    for j in 1..=3 {
        for z in [1,2] {assert_eq!(check(8629,0,j,z,3),j==3);}
    }
    println!("6 remaining-case checks at N=4315");
}
