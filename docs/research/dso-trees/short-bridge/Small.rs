// Computation on explicit weighted paths, in a ring with power-of-two modulus.
fn path(weights: &[u128], modulus: u128) -> Vec<u128> {
    let mut old = vec![1];
    let mut current = vec![1];
    for &weight in weights {
        let mut next = current.clone();
        next.resize(next.len().max(old.len()+1),0);
        for (i, &coefficient) in old.iter().enumerate() {
            next[i+1]=(next[i+1]+weight*coefficient)%modulus;
        }
        old=current;
        current=next;
    }
    current
}
fn inverse(a:u128,p:u128)->u128{
    assert_eq!(a%2,1);
    (1..p).step_by(2).find(|&b|a*b%p==1).unwrap()
}
fn r(d:u128,p:u128)->u128{
    if d%2==0 {18*(d-1)*(d*d+1)*inverse((d+1).pow(2)%p,p)%p}
    else {9*(d-1)*((d*d+1)/2)*inverse(((d+1)/2).pow(2)%p,p)%p}
}
fn c(d:u128,p:u128)->u128{
    if d%8==2 {9*((d*d+4)/8)*inverse(((d+2)/4).pow(2)%p,p)%p}
    else if d%4==0 {9*(d*d+4)/2*inverse(((d+2)/2).pow(2)%p,p)%p}
    else{18*(d*d+4)*inverse((d+2).pow(2)%p,p)%p}
}
fn main() {
    let mut count=0;
    for d in (2u128..=200).step_by(8) {
        for e in (5u128..=500).step_by(16) {
            let p=64;
            let q=path(&[r(d,p),c(d,p),9,c(e,p),r(e,p)],p);
            assert_eq!(q[2]%8,0);
            if d%16==10 {assert_eq!(q[2]%16,0);}
            assert_eq!(q[3]%8,0);
            assert_eq!(q[3]%16,8);
            let permissible=(0..16).any(|a| (0..16).any(|b| (0..16).any(|z| {
                (2*a+2*b*b)%8==q[1]%8 &&
                (a*a+4*b*z)%16==q[2]%16 &&
                (2*z*z)%16==q[3]%16
            })));
            assert_eq!(permissible,d%16==2);
            count+=1;
        }
    }
    println!("length-three low-valuation checks={count}");
}
