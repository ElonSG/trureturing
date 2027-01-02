// Exhaustively test the second-coefficient calculation on finite examples.
fn valuation(mut x:u128)->u32 {
    let mut v=0;
    while x%2==0 {x/=2;v+=1;}
    v
}
fn path(weights:&[u128],modulus:u128)->Vec<u128>{
    let mut a=vec![1u128];
    let mut b=vec![1u128];
    for &w in weights {
        let mut c=b.clone();
        c.resize(b.len().max(a.len()+1),0);
        for (i,&x) in a.iter().enumerate() {
            c[i+1]=c[i+1].wrapping_add(w.wrapping_mul(x))%modulus;
        }
        a=b;
        b=c;
    }
    b
}
fn main(){
    let mut checked=0;
    let mut contradictions=0;
    let mut one_r=0;
    for d in 3u128..=36 {
        for e in d..=36 {
            let scale=6*(d+1)*(e+1)*(d+2)*(e+2);
            let unit=scale/6;
            let r=|a:u128| (a-1)*scale.pow(2)*(a*a+1)/(2*(a+1).pow(2));
            let c=|a:u128| scale.pow(2)*(a*a+4)/(2*(a+2).pow(2));
            let i=scale.pow(2)/4;
            let b=valuation(unit)*2;
            let class=|a:u128| if valuation(r(a)) < b {2}
                else if valuation(c(a)) < b {3}
                else if valuation(c(a))==b {1} else {0};
            let x=class(d);
            let y=class(e);
            let j=usize::from(x>=2)+usize::from(y>=2);
            let mut w=1;
            for a in [d,e]{
                if class(a)==2 {w*=r(a);}
                if class(a)==3 {w*=c(a);}
            }
            for l in 5usize..=14 {
                let mut weights=vec![r(d),c(d)];
                weights.extend(std::iter::repeat(i).take(l-2));
                weights.push(c(e));
                weights.push(r(e));
                let modulus=1u128<<96;
                let coeff=path(&weights,modulus);
                let mut normalized=vec![];
                for (m,&u) in coeff.iter().enumerate().take(j+3) {
                    let shift=valuation(w) as i32+(m as i32-j as i32)*b as i32;
                    assert!(shift<94);
                    let q=if shift>=0 {assert_eq!(u%(1u128<<shift),0);(u>>shift)%4} else {(u<<(-shift))%4};
                    let mut z=w>>valuation(w);
                    if (m-j.min(m))%2==1 {z*=(unit>>valuation(unit)).pow(2);}
                    normalized.push(q*z%4);
                }
                assert_eq!(normalized[j]%2,1);
                let n=l-1+usize::from(x==1)+usize::from(y==1)-usize::from(x==3)-usize::from(y==3);
                if n%2==0{assert_eq!(normalized[j+1]%2,1);}
                if n%2==1 {assert_eq!(normalized[j],1);}
                if j%2!=(valuation(w) as usize)%2 {contradictions+=1;}
                if n%2==1 && n>=5 && (x<2&&y<2||x==2&&y==2||x==3&&y==3||
                    x==2&&y<2||y==2&&x<2){
                    let k=(n-1)/2;
                    let a=(k-1) as u128;
                    let c=if k>=4 {((k-2)*(k-3)/2) as u128} else {0};
                    let delta=(normalized[j+2]+4-(a*a+2*c)%4)%4;
                    if (x==2)^(y==2) {
                        assert_eq!(delta,0,"d={d} e={e} L={l}");
                        one_r+=1;
                    } else {
                        assert_eq!(delta,2,"d={d} e={e} L={l}");
                        contradictions+=1;
                    }
                }
                checked+=1;
            }
        }
    }
    println!("checked={checked}, parity or second coefficient={contradictions}, single-R cancellations={one_r}");
}
