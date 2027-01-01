use std::collections::HashMap;
use std::time::Instant;

fn winning(
    staller: u16,
    dominator: u16,
    staller_moves: bool,
    dominator_bias: u32,
    closed: &[u16; 10],
    cache: &mut HashMap<(u16, u16, bool), bool>,
) -> bool {
    if closed.iter().all(|&row| row & dominator != 0) {
        return true;
    }
    if closed.iter().any(|&row| row & staller == row) {
        return false;
    }
    let state = (staller, dominator, staller_moves);
    if let Some(&answer) = cache.get(&state) {
        return answer;
    }
    let remaining = ((1 << closed.len()) - 1) & !(staller | dominator);
    assert_ne!(remaining, 0);
    let bias = if staller_moves { 2 } else { dominator_bias };
    let moves = bias.min(remaining.count_ones());
    let mut candidate = remaining;
    let mut answer = staller_moves;
    while candidate != 0 {
        if candidate.count_ones() == moves {
            let outcome = if staller_moves {
                winning(staller | candidate, dominator, false, dominator_bias, closed, cache)
            } else {
                winning(staller, dominator | candidate, true, dominator_bias, closed, cache)
            };
            if outcome != staller_moves {
                answer = outcome;
                break;
            }
        }
        candidate = (candidate - 1) & remaining;
    }
    cache.insert(state, answer);
    answer
}

fn main() {
    let started = Instant::now();
    let mut closed = [0u16; 10];
    for (v, row) in closed.iter_mut().enumerate() {
        *row = (1 << v) | (1 << ((v + 1) % 10)) | (1 << ((v + 9) % 10));
    }
    for a in 1..=4 {
        let mut cache = HashMap::new();
        let outcome = winning(0, 0, true, a, &closed, &mut cache);
        assert_eq!(outcome, a == 4);
        println!("C10 a={a} b=2 DominatorWins={outcome} visited_nonterminal={}", cache.len());
    }
    println!("stop=resolved all requested root positions; elapsed={:?}", started.elapsed());
}
