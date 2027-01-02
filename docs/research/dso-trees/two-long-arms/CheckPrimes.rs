fn jacobi(mut a:i128, mut n:i128)->i128{
    assert!(n%2==1 && n>0);
    let mut out=1;
    a=a.rem_euclid(n);
    while a!=0 {
        while a%2==0 {
            a/=2;
            if n%8==3||n%8==5 {out=-out;}
        }
        if a%4==3&&n%4==3 {out=-out;}
        (a,n)=(n%a,a);
    }
    if n==1 {out} else {0}
}
fn main(){
    let mut tested=0;
    for d in (14i128..=100_000).step_by(8) {
        if d%3!=2 || (d-2)%9!=0 {continue;}
        let v=(d+1)/3;
        assert_eq!(v%8,5);
        assert_eq!(v%3,1);
        assert_eq!(jacobi(-6,v),-1);
        tested+=1;
    }
    println!("Jacobi checks={tested}");
}
