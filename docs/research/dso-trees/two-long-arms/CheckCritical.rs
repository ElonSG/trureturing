fn power(mut value: i128, mut exponent: usize, modulus: i128) -> i128 {
    let mut out = 1;
    value = value.rem_euclid(modulus);
    while exponent > 0 {
        if exponent%2!=0 {
            out = out*value%modulus;
        }
        exponent/=2;
        value=value*value%modulus;
    }
    out
}

fn valuation(mut value: i128, p: i128) -> usize {
    assert_ne!(value,0);
    let mut out=0;
    while value%p==0 {
        value/=p;
        out+=1;
    }
    out
}

fn main() {
    let p = 3i128.pow(19);
    let inv = |a| {
        assert_ne!(a%3,0);
        power(a,(2*p/3-1) as usize,p)
    };
    let mut tested = 0;
    for d in (5i128..=500).step_by(3) {
        if (d+1)%9==0 { continue; }
        let v=(d+1)/3;
        let c=18*(d*d+4)*inv((d+2).pow(2))%p;
        let cp=2*(d*d+1)*inv(v*v)%p;
        for h in 1usize..=4 {
            for l in h+1..=6 {
                let t=valuation(d-2,3);
                let e=if t<l-h {2*l-t} else {h+l};
                let base=3i128.pow((2*(h+l)) as u32);
                if base>p/3 {continue;}
                let mut got = vec![];
                for z in 0..3 {
                    let q=3i128.pow(e as u32)*z;
                    let w=1-q;
                    let lam=9*w;
                    let u=inv(w);
                    let y=u*(1+lam).pow(2)%p;
                    let f=|n| (q+power(lam,n-1,p)*w*(1-81*w)).rem_euclid(p);
                    let rho=c*inv(u*(1+lam))%p;
                    let tval=(1-(d-2)*cp*inv(y)).rem_euclid(p);
                    let n=(tval*f(h+1)%p*f(l+1)-rho*
                        ((f(h)*f(l+1)+f(l)*f(h+1))%p)).rem_euclid(p);
                    assert_eq!(n%base,0);
                    got.push(n/base%3);
                }
                let mut expected = vec![];
                let coeff=(-((d-2)/3i128.pow(t as u32))*cp*inv(100)).rem_euclid(3);
                for z in 0..3 {
                    expected.push((if t<l-h {coeff*z-1}
                        else if t>l-h {z*z-1} else {z*z+coeff*z-1}).rem_euclid(3));
                }
                assert_eq!(got,expected,"d={d}, h={h}, l={l}, t={t}");
                tested+=1;
            }
        }
    }
    println!("two-arm ternary critical normalization checked={tested}");
}
