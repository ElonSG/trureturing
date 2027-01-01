use std::collections::{BTreeMap, VecDeque};
use std::time::Instant;

fn diameter(graph: &[Vec<usize>]) -> Option<usize> {
    let mut maximum = 0;
    for root in 0..graph.len() {
        let mut distance = vec![usize::MAX; graph.len()];
        let mut queue = VecDeque::from([root]);
        distance[root] = 0;
        while let Some(v) = queue.pop_front() {
            for &w in &graph[v] {
                if distance[w] == usize::MAX {
                    distance[w] = distance[v] + 1;
                    queue.push_back(w);
                }
            }
        }
        for d in distance {
            if d == usize::MAX {
                return None;
            }
            maximum = maximum.max(d);
        }
    }
    Some(maximum)
}

fn fill_row(
    v: usize,
    w: usize,
    degree_left: &mut [usize],
    graph: &mut [Vec<usize>],
    histogram: &mut BTreeMap<Option<usize>, usize>,
) {
    if v == graph.len() {
        *histogram.entry(diameter(graph)).or_default() += 1;
        return;
    }
    if degree_left[v] == 0 {
        fill_row(v + 1, v + 2, degree_left, graph, histogram);
        return;
    }
    if w >= graph.len() || degree_left[v] > graph.len() - w {
        return;
    }
    fill_row(v, w + 1, degree_left, graph, histogram);
    if degree_left[w] == 0 {
        return;
    }
    degree_left[v] -= 1;
    degree_left[w] -= 1;
    graph[v].push(w);
    graph[w].push(v);
    fill_row(v, w + 1, degree_left, graph, histogram);
    graph[w].pop();
    graph[v].pop();
    degree_left[v] += 1;
    degree_left[w] += 1;
}

fn histogram(degrees: &[usize]) -> BTreeMap<Option<usize>, usize> {
    let mut graph = vec![vec![]; degrees.len()];
    let mut observed = BTreeMap::new();
    fill_row(0, 1, &mut degrees.to_vec(), &mut graph, &mut observed);
    observed
}

fn main() {
    let started = Instant::now();
    let original = histogram(&[3, 3, 2, 2, 2, 2, 2, 2, 2]);
    let primed = histogram(&[4, 2, 2, 2, 2, 2, 2, 2]);
    println!("unprimed: {original:?}");
    println!("primed: {primed:?}");
    assert_eq!(original.get(&Some(3)), Some(&2520));
    assert_eq!(primed.keys().filter_map(|x| *x).collect::<Vec<_>>(), vec![4]);
    let tails = |h: &BTreeMap<Option<usize>, usize>| -> (usize, usize) {
        let total = h.iter().filter(|(d, _)| d.is_some()).map(|(_, &c)| c).sum();
        let above = h.iter().filter(|(d, _)| d.is_some_and(|n| n > 3)).map(|(_, &c)| c).sum();
        (above, total)
    };
    let (t, n) = tails(&original);
    let (tp, np) = tails(&primed);
    assert!(n > 0 && np > 0 && tp * n > t * np);
    println!("Pr(D>3)={t}/{n}; Pr(D'>3)={tp}/{np}; stop=exhausted degree-constrained supports; elapsed={:?}", started.elapsed());
}
