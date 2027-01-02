fn mul(mut a:u128, mut b:u128, p:u128) -> u128 {
    a %= p;
    b %= p;
    if let Some(x) = a.checked_mul(b) { return x%p; }
    let mut out = 0;
    while b>0 {
        if b%2==1 { out = (out+a)%p; }
        b /= 2;
        a = (a+a)%p;
    }
    out
}

fn product(a:&[u128], b:&[u128], p:u128)->Vec<u128>{
    let mut c=vec![0;a.len()+b.len()-1];
    for (i,&x) in a.iter().enumerate(){
        for (j,&y) in b.iter().enumerate(){
            c[i+j]=(c[i+j]+mul(x,y,p))%p;
        }
    }
    c
}

fn matching(lengths:&[usize], scale:usize, p:u128)->Vec<u128>{
    let mut parent=vec![0];
    let mut deg=vec![0];
    for &n in lengths {
        let mut x=0;
        for _ in 0..n {
            parent.push(x);
            deg[x]+=1;
            deg.push(1);
            x=parent.len()-1;
        }
    }
    let mut total=vec![vec![1];parent.len()];
    let mut free=total.clone();
    for y in (1..parent.len()).rev() {
        let x=parent[y];
        let (a,b)=(deg[x],deg[y]);
        let w=scale*scale*(a*a+b*b);
        let denom=2*(a+b)*(a+b);
        assert_eq!(w%denom,0);
        let w=(w/denom) as u128;
        let mut full=product(&total[x],&total[y],p);
        let matched=product(&free[x],&free[y],p);
        full.resize(full.len().max(matched.len()+1),0);
        for (i,z) in matched.into_iter().enumerate() {
            full[i+1]=(full[i+1]+mul(z,w,p))%p;
        }
        free[x]=product(&free[x],&total[y],p);
        total[x]=full;
    }
    total.remove(0)
}

fn main() {
    let mut counts=[0;3];
    let mut both=0;
    for d in 3..=8 {
        if (d+2)%9==0 {continue;}
        let k=match d%3 {0=>0,1=>1,_=>2};
        let t=if k==1 {(d+2)/3} else {d+2};
        for step in 1..=2 {
            for first in 2..=3 {
                let lengths=(0..d).map(|j| first+step*j).collect::<Vec<_>>();
                let n=lengths[k]-1;
                let h=lengths.iter().map(|&l|(l-1).min(n)).sum::<usize>()-usize::from(k==1);
                if h>34 {continue;}
                let p=9_u128.pow((h+1) as u32);
                let mut full=matching(&lengths,6*t,p);
                let odd = lengths.iter().filter(|n| *n%2==1).count();
                let m = lengths.iter().map(|n| n/2).sum::<usize>() + usize::from(odd>0);
                full.resize(m+1,0);
                let mut ok=0;
                for z in [1,4] {
                    let v=(p+1-9_u128.pow(n as u32)*z)%p;
                    let lambda=mul(9,v,p);
                    let a=mul((t*t) as u128,mul(1+lambda,1+lambda,p),p);
                    let mut rebased=full[0];
                    let mut pow=1;
                    for (index,&x) in full[1..].iter().enumerate() {
                        pow=mul(pow,v,p);
                        let term = mul(x,pow,p);
                        let top = mul(a,rebased,p);
                        rebased=if index%2==1 {(top+term)%p}
                            else if top>=term {top-term} else {p-(term-top)};
                    }
                    let digit=rebased/9_u128.pow(h as u32);
                    if rebased%9_u128.pow(h as u32)!=0 {println!("full={full:?} v={v} a={a} p={p} h={h} m={m} rebased={rebased}");}
                    assert_eq!(rebased%9_u128.pow(h as u32),0,"d={d} k={k} z={z} lengths={lengths:?}");
                    if digit==3 || digit==6 {ok+=1;}
                    if k==1 && z==1 {assert!(digit==3 || digit==6);}
                }
                assert!(ok>=1);
                if step==1 {both+=1;}
                counts[k]+=1;
            }
        }
    }
    println!("Exact valuation checks by pivot position: {counts:?}; mixed parity: {both}");
}
