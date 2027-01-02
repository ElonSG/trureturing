fn main(){
    let lengths = [2usize,4,8,30];
    let mut adjacency = vec![Vec::new(); 45];
    let mut next=1;
    for length in lengths {
        let mut here=0;
        for _ in 0..length {
            adjacency[here].push(next);
            adjacency[next].push(here);
            here=next;
            next+=1;
        }
    }
    assert_eq!(next,45);
    let weight = |u:usize,v:usize| -> u128 {
        let a=adjacency[u].len() as u128;
        let b=adjacency[v].len() as u128;
        let q=144*(a*a+b*b);
        let den=2*(a+b)*(a+b);
        assert_eq!(q%den,0);
        assert_eq!(q/den%2,0);
        q/den
    };
    // For each rooted subtree, store the signed sum at one and the leading
    // matching weight and size. The blocked state omits all edges to children.
    let mut states=vec![[(1i128,0usize,1u128);2];45];
    for v in (0..45).rev() {
        let children=adjacency[v].iter().copied().filter(|&u|u>v).collect::<Vec<_>>();
        let mut best=(0i128,0usize,0u128);
        for chosen in 0..=children.len() {
            let mut item=(1i128,0usize,1u128);
            for (k,&u) in children.iter().enumerate() {
                let part=states[u][usize::from(k==chosen)];
                item.0=(item.0*part.0).rem_euclid(25);
                item.1+=part.1;
                item.2*=part.2;
                if k==chosen {
                    item.0=(item.0*(-(weight(v,u) as i128))).rem_euclid(25);
                    item.1+=1;
                    item.2*=weight(v,u);
                }
            }
            if chosen==children.len() {states[v][1]=item;}
            best.0=(best.0+item.0).rem_euclid(25);
            if item.1>best.1 {best.1=item.1;best.2=0;}
            if item.1==best.1 {best.2+=item.2;}
        }
        states[v][0]=best;
    }
    let (p,m,mmax)=states[0][0];
    let root=40u128.pow(2)*6u128.pow(18)*5;
    assert_eq!(m,22);
    assert_eq!(mmax,root*root);
    assert_eq!(p,20);
    println!("vertices=45 edges=44 matching_size={m} P(1) mod 25={p}");
    println!("maximum_weight={mmax} square_root={root}");
}
