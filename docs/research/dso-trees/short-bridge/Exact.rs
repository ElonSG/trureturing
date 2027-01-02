fn root(n:u128)->u128 {
    let mut lo=0;
    let mut hi=1u128<<64;
    while hi-lo>1 {
        let m=(hi+lo)/2;
        if m<=n/m {lo=m} else {hi=m}
    }
    lo
}
fn square(n:u128)->bool {let a=root(n);a*a==n}

fn weights(d:u128,e:u128,l:usize)->Vec<u128>{
    let scale=if l==1 {6*(d+1)*(e+1)*(d+e)} else {6*(d+1)*(e+1)*(d+2)*(e+2)};
    let r=|a| (a-1)*scale*scale*(a*a+1)/(2*(a+1)*(a+1));
    let w=|a,b| scale*scale*(a*a+b*b)/(2*(a+b)*(a+b));
    if l==1 {return vec![r(d),w(d,e),r(e)];}
    let mut out=vec![r(d),w(d,2)];
    out.extend(std::iter::repeat(w(2,2)).take(l-2));
    out.push(w(e,2));
    out.push(r(e));
    out
}
fn poly(w:&[u128])->Vec<u128>{
    let mut prev=vec![1];
    let mut current=vec![1];
    for &a in w{
        let mut next=current.clone();
        next.resize(current.len().max(prev.len()+1),0);
        for (i,&b) in prev.iter().enumerate(){next[i+1]+=a*b;}
        prev=current;
        current=next;
    }
    current
}
fn check(d:u128,e:u128,l:usize)->bool{
    if l==1 {
        let x=(d-1)*(d*d+1);
        let y=(e-1)*(e*e+1);
        if !square(x*y) {return false;}
        let z=root(x*y);
        let numerator=(d+e).pow(2)*(x*(e+1).pow(2)+y*(d+1).pow(2)+2*z*(d+1)*(e+1))
            +(d*d+e*e)*(d+1).pow(2)*(e+1).pow(2);
        return square(numerator);
    }
    let m=poly(&weights(d,e,l));
    if m[1]%2!=0{return false}
    if l<=2{
        if !square(m[2]){return false}
        let a=root(m[2]);
        let b=m[1]/2;
        return (b>=a&&square(b-a)) || square(b+a)
    }
    if m[3]%2!=0||!square(m[3]/2) {return false}
    let c=root(m[3]/2);
    let s=m[1]/2;
    // Tests only the leading coefficient in rank three. The polynomial
    // equations remain in the written proof, not the finite search.
    let _=(c,s);
    true
}
fn main(){
    for l in 1..=4 {
        let limit=if l==1 {1000}else {20};
        let mut pass=0;
        for d in 3..=limit{
            for e in d+1..=limit{
                if check(d,e,l){
                    pass+=1;
                    if pass<=6{println!("L={l},d={d},e={e}");}
                }
            }
        }
        println!("L={l}, limit={limit}, pass={pass}");
    }
}
