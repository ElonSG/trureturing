use std::collections::BTreeSet;

fn gcd(mut a:u128,mut b:u128)->u128{
    while b>0 { (a,b)=(b,a%b); }
    a
}

fn multiply(a:&[bool],b:&[bool])->Vec<bool>{
    let mut result=vec![false;a.len()+b.len()-1];
    for (i,&x) in a.iter().enumerate(){
        if x {
            for (j,&y) in b.iter().enumerate(){
                result[i+j]^=y;
            }
        }
    }
    result
}

fn add_edge(edges:&mut Vec<(usize,usize)>, v:usize, new:&mut usize,len:usize){
    let mut x=v;
    for _ in 0..len {
        edges.push((x,*new));
        x=*new;
        *new+=1;
    }
}

fn audit(h:u32) {
    let b=(1usize<<h)-3;
    let mut es=vec![(0,1),(1,2),(2,3),(4,5),(3,6),(6,4)];
    let mut order=7;
    for (i,a) in [3,b,3,b,3,b].into_iter().enumerate() {
        let remaining=a-es.iter().filter(|&&(j,k)|i==j||i==k).count();
        for len in 2..2+remaining {add_edge(&mut es,i,&mut order,len);}
    }
    assert_eq!(es.len()+1,order);
    let mut d=vec![0u128;order];
    for &(i,j) in &es{d[i]+=1;d[j]+=1;}
    let mut seen=BTreeSet::from([0]);
    loop{
        let prev=seen.len();
        for &(i,j) in &es {
            if seen.contains(&i){seen.insert(j);}
            if seen.contains(&j){seen.insert(i);}
        }
        if seen.len()==prev{break;}
    }
    assert_eq!(seen.len(),order);
    let mut common=1;
    for &(i,j) in &es{
        let sum=d[i]+d[j];
        common=common/gcd(common,sum)*sum;
    }
    let mut odd=Vec::new();
    for &(i,j) in &es{
        let den=d[i]+d[j];
        let final_num=(common/den).pow(2)*(d[i]*d[i]+d[j]*d[j]);
        assert_eq!(final_num%2,0);
        if (final_num/2)%2!=0{odd.push((i,j));}
    }
    assert_eq!(odd,vec![(0,1),(1,2),(2,3),(4,5)]);
    let mut res=vec![false;4];
    for mask in 0usize..1<<odd.len() {
        let mut taken=BTreeSet::new();
        if odd.iter().enumerate().all(|(k,&(i,j))|mask>>k&1==0||(taken.insert(i)&&taken.insert(j))) {
            res[taken.len()/2]^=true;
        }
    }
    assert_eq!(res,[true,false,false,true]);
    assert_eq!(multiply(&[true,true,true],&[true,true]),res);
    println!("h={h} b={b} n={order} edges={} D={common} M1={} M3={}",es.len(),usize::from(res[1]),usize::from(res[3]));
}
fn main(){
    for h in 3..=7 {audit(h);}
}
