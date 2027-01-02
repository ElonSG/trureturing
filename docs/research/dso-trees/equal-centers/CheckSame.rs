// Cross-check the two half-blocks against the original graph determinant.
type Poly=Vec<i128>;
const P:i128=1_000_003;
fn mul(a:&[i128],b:&[i128])->Poly{
    let mut q=vec![0;a.len()+b.len()-1];
    for (i,x) in a.iter().enumerate(){
        for (j,y) in b.iter().enumerate(){q[i+j]=(q[i+j]+x*y).rem_euclid(P);}
    }
    q
}
fn graph(d:usize,l:usize)->Vec<Vec<usize>>{
    let mut adj=vec![vec![]];
    let mut v=0;
    for _ in 0..l{
        let u=adj.len();
        adj.push(vec![v]);
        adj[v].push(u);
        v=u;
    }
    for center in [0,l] {
        for _ in 0..d-1 {
            let u=adj.len();
            adj.push(vec![center]);
            adj[center].push(u);
        }
    }
    adj
}
fn rooted(adj:&[Vec<usize>],v:usize,parent:usize,scale:i128)->(Poly,Poly){
    let mut free=vec![1];
    let mut all=vec![0,1];
    for &w in &adj[v] {
        if w==parent{continue;}
        let (child_free,child_all)=rooted(adj,w,v,scale);
        let a=adj[v].len() as i128;
        let b=adj[w].len() as i128;
        let num=scale*scale*(a*a+b*b);
        let den=2*(a+b).pow(2);
        assert_eq!(num%den,0);
        let edge=num/den%P;
        let used=mul(&free,&child_free);
        all=mul(&all,&child_all);
        for (i,x) in used.iter().enumerate(){all[i]=(all[i]-edge*x).rem_euclid(P);}
        free=mul(&free,&child_all);
    }
    (free,all)
}
fn block(edges:&[i128],diagonal:i128)->Poly{
    let mut prev=vec![1];
    let mut now=vec![0,1];
    for &edge in edges{
        let mut next=mul(&now,&[0,1]);
        for (i,x) in prev.iter().enumerate(){next[i]=(next[i]-edge*x).rem_euclid(P);}
        prev=now;
        now=next;
    }
    for (i,x) in prev.iter().enumerate(){now[i]=(now[i]-diagonal*x).rem_euclid(P);}
    now
}
fn val(mut x:i128)->u32{
    let mut v=0;
    while x%2==0 {x/=2;v+=1;}
    v
}
fn main(){
    let mut graphs=0;
    let mut odd=0;
    let mut even=0;
    for d in 3usize..=80{
        let x=d as i128;
        let scale=6*(x+1)*(x+2);
        let r=18*(x-1)*(x*x+1)*(x+2).pow(2);
        let c=18*(x*x+4)*(x+1).pow(2);
        let i=scale.pow(2)/4;
        for l in 1usize..=24{
            let adj=graph(d,l);
            let full=rooted(&adj,0,usize::MAX,scale).1;
            let k=l/2;
            let mut edges=vec![r];
            if l>=2 && (k>=2 || l%2==1){edges.push(c);}
            let count=if l%2==0 {k.saturating_sub(2)} else {k.saturating_sub(1)};
            edges.extend(std::iter::repeat(i).take(count));
            let (pos,neg)=if l%2==1 {
                (block(&edges,scale/2),block(&edges,-scale/2))
            } else {
                let anti=block(&edges,0);
                edges.push(if k==1 {2*c} else {2*i});
                (block(&edges,0),anti)
            };
            let split=mul(&pos,&neg);
            let zeros=2*(d-2);
            assert_eq!(full.len(),split.len()+zeros);
            assert!(full[..zeros].iter().all(|&v|v==0));
            assert_eq!(full[zeros..],split);
            graphs+=1;
            if l%4==1 && l>=5{
                let v=val(scale/6);
                assert!(!(val(r)<2*v && val(c)<2*v));
                let leading=if val(r)<2*v {val(r)} else if val(c)<2*v {val(c)} else {2*v};
                // At scale 6, the leading and next coefficients in the normalized
                // half characteristic polynomial have the same binary valuation.
                let degree=k+2;
                let mut coeff=vec![0i128;degree+1];
                coeff[degree]=1;
                coeff[degree-1]=-scale/2;
                let edges=[r,c];
                for &e in &edges{
                    coeff[degree-2]-=e;
                    coeff[degree-3]+=e*(scale/2);
                }
                let index=if leading<2*v {degree-2} else {degree};
                let expected=if index==degree {0} else {leading};
                assert_eq!(val(coeff[index]),expected);
                assert_eq!(val(coeff[index-1]),expected+v);
                odd+=1;
            }
            if l%2==0{
                let even_block=if k%2==0{pos}else{neg};
                let mut expected=if k%2==0 {2*r} else {r};
                for _ in 0..k/2 {expected=expected*i%P;}
                let signed=if (even_block.len()-1)/2%2==0 {expected} else {-expected};
                assert_eq!(even_block[0],signed.rem_euclid(P));
                even+=1;
            }
        }
    }
    println!("graphs={graphs}, odd-layer cases={odd}, even-block constants={even}");
}
