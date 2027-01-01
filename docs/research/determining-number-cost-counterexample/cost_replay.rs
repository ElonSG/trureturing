use std::collections::BTreeSet;
use std::time::Instant;

fn stem(branch: usize, layer: usize) -> usize {
    3 + 6 * branch + layer
}

fn swap_pairs(left: usize, right: usize) -> Vec<usize> {
    let mut permutation: Vec<_> = (0..99).collect();
    permutation.swap(left, right);
    permutation
}

fn canon(tree: &[Vec<usize>], labels: &[usize], at: usize, parent: usize) -> String {
    let mut children: Vec<_> = tree[at]
        .iter()
        .copied()
        .filter(|&v| v != parent)
        .map(|v| canon(tree, labels, v, at))
        .collect();
    children.sort_unstable();
    format!("({}:{} )", labels[at], children.join(""))
}

fn rigid(tree: &[Vec<usize>], labels: &[usize], at: usize, parent: usize) -> bool {
    let mut seen = BTreeSet::new();
    for &v in tree[at].iter().filter(|&&v| v != parent) {
        if !rigid(tree, labels, v, at) || !seen.insert(canon(tree, labels, v, at)) {
            return false;
        }
    }
    true
}

fn automorphism(tree: &[Vec<usize>], permutation: &[usize]) -> bool {
    (0..99).all(|a| {
        (0..99).all(|b| tree[a].contains(&b) == tree[permutation[a]].contains(&permutation[b]))
    })
}

fn main() {
    let started = Instant::now();
    let mut tree = vec![vec![]; 99];
    let mut edges = 0;
    let mut edge = |a: usize, b: usize| {
        assert!(!tree[a].contains(&b));
        tree[a].push(b);
        tree[b].push(a);
        edges += 1;
    };
    edge(0, 1);
    edge(0, 2);
    for branch in 0..16 {
        edge(0, stem(branch, 0));
        for layer in 0..3 {
            edge(stem(branch, layer), stem(branch, layer + 1));
        }
        for tip in [4, 5] {
            edge(stem(branch, 3), stem(branch, tip));
        }
    }
    assert_eq!(edges, 98);
    assert_eq!(tree.iter().filter(|n| n.len() == 18).count(), 1);

    let pairs: Vec<_> = std::iter::once((1, 2))
        .chain((0..16).map(|i| (stem(i, 4), stem(i, 5))))
        .collect();
    for &(a, b) in &pairs {
        assert!(automorphism(&tree, &swap_pairs(a, b)));
    }
    for i in 0..16 {
        for j in i + 1..16 {
            let mut swap: Vec<_> = (0..99).collect();
            for k in 0..6 {
                swap.swap(stem(i, k), stem(j, k));
            }
            assert!(automorphism(&tree, &swap));
        }
    }
    let mut fixes = vec![0; 99];
    let mut colors = vec![0; 99];
    for (k, &(a, b)) in pairs.iter().enumerate() {
        fixes[a] = k + 1;
        colors[b] = 1;
    }
    for i in 0..16 {
        for j in 0..4 {
            colors[stem(i, j)] = (i >> j) & 1;
        }
    }
    assert!(rigid(&tree, &fixes, 0, 99));
    assert!(rigid(&tree, &colors, 0, 99));
    let ones: usize = colors.iter().sum();
    assert_eq!(ones, 49);
    let mut weights: Vec<_> = (0u32..32).map(u32::count_ones).collect();
    weights.sort_unstable();
    let least_weight: u32 = weights[..17].iter().sum();
    assert_eq!(least_weight, 28);
    println!("vertices=99 edges={edges} independent_leaf_swaps={} arm_transpositions=120", pairs.len());
    println!("determining witness=17 color class sizes={ones}/{} least binary weight={least_weight}", 99 - ones);
    println!("stop=verified specified graph and leaf/word certificates; elapsed={:?}", started.elapsed());
}
