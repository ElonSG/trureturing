// Check the short-bridge residue calculations from the degree-pair formulas.
fn valuation(mut a: u128, p: u128) -> usize {
    assert!(a != 0);
    let mut k = 0;
    while a % p == 0 {
        a /= p;
        k += 1;
    }
    k
}

fn unit(a: u128, b: u128, p: u128, modulus: u128) -> (i32, u128) {
    let v = valuation(a,p);
    let w = valuation(b,p);
    let n = a / p.pow(v as u32) % modulus;
    let d = b / p.pow(w as u32) % modulus;
    let inv = (1..modulus).find(|&i| i*d%modulus == 1).unwrap();
    (v as i32-w as i32, n*inv%modulus)
}

fn normalized(a: u128,b: u128) -> u128 {
    let (v,u)=unit(a,b,2,16);
    assert!(v>=0);
    (u<<v)%16
}

fn edge(a: u128, b: u128) -> (u128,u128) {
    (18*(a*a+b*b),(a+b).pow(2))
}

fn r(a: u128) -> (u128,u128) {
    let (x,y)=edge(a,1);
    ((a-1)*x,y)
}

fn f(a: u128) -> (u128,u128) {
    let (x,y)=r(a);
    (x/18,y)
}

fn coeffs(weights: &[u128]) -> Vec<u128> {
    let mut p=vec![1];
    let mut q=vec![1];
    for &w in weights {
        let mut s=q.clone();
        s.resize(q.len().max(p.len()+1),0);
        for (j,&x) in p.iter().enumerate() {
            s[j+1]=(s[j+1]+w*x)%16;
        }
        p=q;
        q=s;
    }
    q
}

fn scaled(x:u128,y:u128,s:i32)->u128 {
    let (v,u)=unit(x,y,2,32);
    assert!(v>=s);
    if v-s>=5 {0} else {(u<<(v-s))%32}
}

fn negative_r_case(d:u128,e:u128) {
    let (rd,bd)=r(d);
    let (re,be)=r(e);
    let (cd,dd)=edge(d,2);
    let (ce,de)=edge(e,2);
    let s=unit(rd,bd,2,8).0;
    let t=unit(re,be,2,8).0;
    assert!(s<0 && s<t);
    let x=scaled(rd,bd,s);
    let y=scaled(cd,dd,s);
    let z=scaled(ce,de,s);
    let w=scaled(re,be,s);
    let m1=(x+y+z+w)%32;
    let m2=(x*w+x*z+y*w)%32;
    let possible=(0..32).any(|a|a*a%32==m2 && (m1+64-2*a)%8==1);
    if possible {
        assert!(s==-1 && d%16==3 && (e%4==0 || e%16==1));
    }
}
fn main() {
    let mut endpoints=0;
    let mut pairs=0;
    let mut small=0;
    let mut negative=0;
    for a in 3u128..=130 {
        let (ra,rb)=r(a);
        let (ca,cb)=edge(a,2);
        let (fa,fb)=f(a);
        let (v,u)=unit(fa,fb,2,8);
        if a%2==0 {
            assert_eq!((v,u),(0,[7,5,3,1][(a%8/2) as usize]));
        } else if a%4==1 {
            let k=valuation(a-1,2);
            assert_eq!((v,u),(k as i32-1,((a-1)>>k)*((a*a+1)/2)%8));
        } else {
            let k=valuation(a+1,2);
            assert_eq!((v,u),(2-2*k as i32,[5,3,1,7][(a%16/4) as usize]));
        }
        let (s,t)=unit(fa,fb,3,3);
        match a%3 {
            0 => assert_eq!((s,t),(0,2)),
            1 => assert!(s>0),
            2 => assert_eq!((s,t),(-2*valuation(a+1,3) as i32,2)),
            _=>unreachable!(),
        }
        let (rv,_)=unit(ra,rb,2,8);
        let (cv,_)=unit(ca,cb,2,8);
        match a%8 {
            0|4 => assert_eq!((rv,cv),(1,1)),
            1|5 => {
                assert!(rv>=2);
                assert_eq!(normalized(ca,cb),10);
            }
            2 => {
                assert_eq!(normalized(ra,rb),10);
                assert_eq!(normalized(ca,cb)%8,if a%16==2 {1}else{5});
            }
            3|7 => assert_eq!((rv,cv),(3-2*valuation(a+1,2) as i32,1)),
            6 => assert_eq!((rv,cv),(1,4-2*valuation(a+2,2) as i32)),
            _=>unreachable!(),
        }
        endpoints+=1;
        for b in 3u128..=130 {
            let (v,u)=unit(a*a+b*b,(a+b).pow(2),2,8);
            let (x,y)=(valuation(a,2),valuation(b,2));
            if x==y {
                assert_eq!(v,1-2*(valuation(a+b,2)-x) as i32);
                assert_eq!(u%4,1);
            } else {
                assert_eq!((v,u),(0,if x.abs_diff(y)==1 {5}else{1}));
            }
            if a%4==1 && b%4==0 && valuation(a-1,2)%2==1 {
                let num=(b*b+3)*(a+b).pow(2)-2*a*(b+1).pow(2);
                let den=(b+1).pow(2)*(a+b).pow(2);
                assert_eq!(unit(num,den,2,8),(0,1));
            }
            pairs+=1;
            if a%4==3 && (b%4==0 || b%4==1 || b%4==3) && rv<unit(r(b).0,r(b).1,2,8).0 {
                negative_r_case(a,b);
                negative+=1;
            }
            if rv<0 || cv<0 || b%4==3 || b%8==6 {continue}
            let (ra2,rb2)=r(b);
            let (ca2,cb2)=edge(b,2);
            let (x,y,z,w)=(normalized(ra,rb),normalized(ca,cb),normalized(ca2,cb2),normalized(ra2,rb2));
            let m2=coeffs(&[x,y,z,w]);
            let m3=coeffs(&[x,y,9,z,w]);
            let m4=coeffs(&[x,y,9,9,z,w]);
            assert_eq!(m2[2],(x*w+x*z+y*w)%16);
            assert_eq!(m3[2],(x*(9+z+w)+y*(z+w)+9*w)%16);
            assert_eq!(m3[3],9*x*w%16);
            assert_eq!(m4[2],((x+y)*(z+w)+9*(2*x+2*w+y+z))%16);
            assert_eq!(m4[3],9*(x*z+2*x*w+y*w)%16);
            if a%4==0 && (b%4==0 || b%4==1) {assert_eq!(m2[2],12);}
            if a%4==1 && b%4==1 {
                if (a%8==5) != (b%8==5) {assert_eq!(m2[2],8);}
                else {assert_eq!(m2[2],0);assert_eq!(m2[1]%8,4);}
            }
            if a%8==2 && b%8==2 {
                assert_eq!(m2[2]%8,0);
                assert_eq!(m2[1]%8,if a%16==b%16 {6}else{2});
                assert_eq!(m4[3]%8,4);
            }
            if a%8==2 && b%4==1 && valuation(b-1,2)%2==0 {
                let h=valuation(b-1,2)/2;
                let first_ok=(a%16==2)==(h==1);
                assert_eq!(m3[1]%8,if first_ok {2}else{6});
                assert_eq!(m3[2],if a%16==2 {8}else{0});
            }
            if a%4==0 && b%4==0 {
                assert_eq!(m4[1]%8,2);
                assert_eq!(m4[2]%8,4);
                assert_eq!(m4[3],0);
            }
            if a%4==1 && b%4==1 {
                assert_eq!(m4[2],8);
                assert_eq!(m4[3],if a%8!=b%8 {8}else{0});
            }
            if a%4==0 && b%4==1 {assert_eq!(m4[3]%8,4);}
            small+=1;
        }
    }
    println!("endpoint rows={endpoints}, adjacent units={pairs}, regular pairs={small}, nonintegral leaf cases={negative}");
}
