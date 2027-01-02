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

fn valuation(mut x:usize) -> usize {
    assert!(x>0);
    let mut e=0;
    while x%3==0 {x/=3;e+=1;}
    e
}

fn main(){
    let mut by_pivot=[0;4];
    let mut total=0;
    let mut mixed=0;
    for d in 4..=30 {
        let l=(d+1)*(d+2);
        for b in 3..=d.min(7) {
            let r=d-b;
            if r==0 {continue}
            let w=(2*valuation(d+1)).min(2+valuation(r));
            let p=3_i128.pow(w as u32);
            let aa=(l*l) as i128 - (18*r*(d*d+1)*(d+2)*(d+2)) as i128;
            let bb=(2*(d*d+4)*(d+1)*(d+1)) as i128;
            let a=aa/p;
            let c=bb/p;
            assert_eq!(aa%p,0);
            assert_eq!(bb%p,0);
            let k=if c%3==0 {
                assert_ne!(a%3,0);
                0
            } else {
                assert_eq!(w%2,0);
                match (a*c).rem_euclid(3) {0=>1,1=>2,_=>0}
            };
            for first in 2..=3 {
                for step in 1..=2 {
                    let mut lengths=vec![1;r];
                    lengths.extend((0..b).map(|i|first+i*step));
                    let m=1+lengths.iter().map(|n|n/2).sum::<usize>();
                    let n=lengths[r+k]-1;
                    let h=lengths[r..].iter().map(|&x| (x-1).min(n)).sum::<usize>()+(m-1)*valuation(l)+w/2;
                    if h>34 { continue; }
                    let modulus=9_u128.pow((h+1) as u32);
                    let mut full=matching(&lengths,6*l,modulus);
                    full.resize(m+1,0);
                    let mut successes=0;
                    for z in [1,2,4,5] {
                        let v=(modulus+1-9_u128.pow(n as u32)*z)%modulus;
                        let lambda=mul(9,v,modulus);
                        let y=mul((l*l) as u128,mul(1+lambda,1+lambda,modulus),modulus);
                        let mut result=1;
                        let mut power=1;
                        for (index,&x) in full[1..].iter().enumerate() {
                            power=mul(power,v,modulus);
                            let term=mul(x,power,modulus);
                            let top=mul(result,y,modulus);
                            result=if index%2==1 {(top+term)%modulus}
                                else if top>=term {top-term} else {modulus-(term-top)};
                        }
                        let divisor=9_u128.pow(h as u32);
                        assert_eq!(result%divisor,0,"d={d} r={r} k={k} w={w} z={z}");
                        let digit=result/divisor;
                        if digit==3 || digit==6 {successes+=1;}
                        if w%2==1 && z==1 {assert!(digit==3 || digit==6);}
                    }
                    assert!(successes>0,"d={d} r={r} k={k} w={w}");
                    by_pivot[if c%3==0 {3} else {k}] += 1;
                    total+=1;
                    if step==1 {mixed+=1;}
                }
            }
        }
    }
    println!("total={total} mixed={mixed} cases={by_pivot:?}");
}
