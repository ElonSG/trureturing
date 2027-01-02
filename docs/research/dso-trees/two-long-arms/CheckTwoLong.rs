// Independently regenerate the weighted graph and its rooted matching polynomial.
type Poly = Vec<u128>;

fn mul(a: &[u128], b: &[u128]) -> Poly {
    let mut c = vec![0; a.len()+b.len()-1];
    for (i,x) in a.iter().enumerate() {
        for (j,y) in b.iter().enumerate() { c[i+j] += x*y; }
    }
    c
}

fn rooted(adj: &[Vec<usize>], v: usize, parent: usize, scale: u128) -> (Poly,Poly) {
    let mut free = vec![1];
    let mut all = vec![1];
    for &child in &adj[v] {
        if child == parent { continue; }
        let (child_free, child_all)=rooted(adj,child,v,scale);
        let a=adj[v].len() as u128;
        let b=adj[child].len() as u128;
        let num=scale*scale*(a*a+b*b);
        let den=2*(a+b).pow(2);
        assert_eq!(num%den,0);
        let wt=num/den;
        let used=mul(&free,&child_free);
        all=mul(&all,&child_all);
        all.resize(all.len().max(used.len()+1),0);
        for (i,x) in used.iter().enumerate() { all[i+1]+=wt*x; }
        free=mul(&free,&child_all);
    }
    (free,all)
}

fn graph(d: usize, a: usize, b: usize) -> Vec<Vec<usize>> {
    let mut adj=vec![vec![]];
    for len in [a,b].into_iter().chain(std::iter::repeat(1).take(d-2)) {
        let mut v=0;
        for _ in 0..len {
            let u=adj.len();
            adj.push(vec![v]);
            adj[v].push(u);
            v=u;
        }
    }
    adj
}

fn mod_multiply(a: &[u128], b: &[u128], p: u128) -> Poly {
    mul(a,b).into_iter().map(|x|x%p).collect()
}

fn modular_rooted(adj: &[Vec<usize>], v: usize, parent: usize, scale: u128, p: u128)
    -> (Poly,Poly)
{
    let mut free=vec![1];
    let mut all=vec![1];
    for &child in &adj[v] {
        if child==parent {continue;}
        let (child_free,child_all)=modular_rooted(adj,child,v,scale,p);
        let a=adj[v].len() as u128;
        let b=adj[child].len() as u128;
        let num=scale*scale*(a*a+b*b);
        let den=2*(a+b).pow(2);
        assert_eq!(num%den,0);
        let wt=num/den%p;
        let used=mod_multiply(&free,&child_free,p);
        all=mod_multiply(&all,&child_all,p);
        all.resize(all.len().max(used.len()+1),0);
        for (i,x) in used.iter().enumerate(){all[i+1]=(all[i+1]+wt*x)%p;}
        free=mod_multiply(&free,&child_all,p);
    }
    (free,all)
}


fn main() {
    let mut exact=0;
    for d in 3usize..=14 {
        for n1 in 2usize..=4 {
            for n2 in n1+1..=6 {
                let adj=graph(d,n1,n2);
                let x=d as u128;
                let a=(x+1).pow(2);
                let b=(x+2).pow(2);
                let scale=6*(x+1)*(x+2);
                let r=18*(x-2)*(x*x+1)*b;
                let c=18*(x*x+4)*a;
                let i=9*a*b;
                let l=10*a*b;
                let m=rooted(&adj,0,usize::MAX,scale).1;
                let u=n1/2;
                let v=n2/2;
                assert_eq!(m.len(),u+v+2);
                assert_eq!(m[1],r+2*c+(n1+n2-4) as u128*i+2*l);
                if n1%2==0 && n2%2==0 {
                    assert_eq!(m[u+v+1],r*l*l*i.pow((u+v-2) as u32));
                } else if n1%2!=n2%2 {
                    let k=if n1%2==1 {u} else {v};
                    assert_eq!(m[u+v+1],l*i.pow((u+v-2) as u32)*(r*(i+k as u128*l)+c*l));
                }
                exact+=1;
            }
        }
    }
    let mut mod_four=0;
    for d in (10usize..=70).step_by(8) {
        for a in 2usize..=12 {
            for b in a+1..=15 {
                let adj=graph(d,a,b);
                let x=d as u128;
                let m=modular_rooted(&adj,0,usize::MAX,3*(x+1)*(x+2)/2,4).1;
                if (a+b)%2==1 {
                    assert_eq!(m[1]%2,1);
                } else {
                    let k=(a+b-2)/2;
                    let c1=(k-1) as u128;
                    let c2=if k>=4 {((k-2)*(k-3)/2) as u128} else {0};
                    assert_eq!((m[2]+4-(c1*c1+2*c2)%4)%4,2);
                }
                mod_four+=1;
            }
        }
    }
    let mut modular_values=0;
    for d in (14usize..=400).step_by(16) {
        if d%3!=2 || (d+1)%9==0 || (d-2)%9==0 {continue;}
        let result=constructed_uf(d,7,8);
        assert_eq!(result,5,"d={d}");
        modular_values+=1;
    }
    println!("exact graphs={exact}, binary graphs={mod_four}, units={modular_values}");
}

fn unit_subtree(adj: &[Vec<usize>], v: usize, parent: usize) -> (u128,u128) {
    let mut free = 1;
    let mut all = 1;
    for &child in &adj[v] {
        if child == parent {continue;}
        let (child_free,child_all)=unit_subtree(adj,child,v);
        let a=adj[v].len() as u128;
        let b=adj[child].len() as u128;
        let mut num=2*(a*a+b*b);
        let mut den=(a+b).pow(2);
        while den%2==0 {assert_eq!(num%2,0);num/=2;den/=2;}
        // Every odd residue is its own inverse modulo eight.
        let weight=num*den%8;
        all=(all*child_all+3*weight*free*child_free)%8;
        free=free*child_all%8;
    }
    (free,all)
}

fn constructed_uf(d: usize, n1: usize, n2: usize) -> u128 {
    let x=d as u128;
    let adj=graph(d,n1,n2);
    let scale=3*(x+1)*(x+2)/2;
    let mut free=1;
    let mut all=(scale/2).pow(2)%8;
    for &v in &adj[0] {
        let (child_free,child_all)=unit_subtree(&adj,v,0);
        let a=adj[0].len() as u128;
        let b=adj[v].len() as u128;
        let num=scale*scale*(a*a+b*b);
        let den=2*(a+b).pow(2);
        assert_eq!(num%den,0);
        let weight=num/den;
        all=(all*child_all+3*weight*free*child_free)%8;
        free=free*child_all%8;
    }
    all
}
