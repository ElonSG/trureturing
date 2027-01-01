# Sharpness of the Staller-start bias bound

For all integers `2 ≤ b ≤ D`, there is a finite connected simple graph `G` with minimum degree `b`, maximum degree `D` and Staller-start threshold `a'_b(G)=bD`. This gives an affirmative answer to Problem 1 of Brešar, Bujtás, Dokyeesun and Dravec. The graph family and two-turn argument were disclosed in issue #44895. The Lean proof checks that argument and formalizes the upper strategy from Proposition 3(iv). [Published paper, Proposition 3(iv) and Problem 1](https://dmtcs.episciences.org/en/articles/15392/download) · [Issue #44895](https://github.com/the-omega-institute/trureturing/issues/44895)

## The graph and strategies

For each `i∈{1,…,b}`, take a root `r_i` and `D` children `x_ij`. Each child has `b−1` private vertices `y_ijt`. Include the root-child edges and the edges from each child to its private vertices. For each fixed `(j,t)`, join the `b` vertices `y_ijt` into a clique. These are all the edges. The roots have degree `D`. Each child and each private vertex has degree `b`. For any two distinct roots, going through their corresponding children and private vertices gives a path between them.

At bias `a < bD`, Staller takes all `b` roots. The remaining vertices partition into `bD` blocks, one at each child. A block consists of its child and that child's `b−1` private vertices. Dominator's first move hits at most `a` blocks. An untouched block, together with its root, is the child's whole closed neighborhood. Dominator has yet to dominate that child, and Staller can take the `b` vertices of its block on the second turn. This stops every subthreshold Dominator strategy.

At bias `bD`, Dominator's reply claims every still-unplayed neighbor of every newly claimed Staller vertex. At most `bD` vertices are required. The move can be filled from the unplayed vertices up to the prescribed bias, or can take all remaining vertices. Before each Staller turn every old Staller vertex has no unplayed neighbor. A closed neighborhood claimed by Staller in her next move would therefore have to fit inside that one move. Every closed neighborhood contains at least `b+1` vertices, so this is impossible. As the number of unplayed vertices falls, a terminal position with no Staller win gives a Dominator dominating set.

## Model and verification

The board is a finite vertex type with a decidable simple-graph adjacency relation. Each move is a subset of the unclaimed vertices of size the minimum of the player’s bias and the number of unclaimed vertices. The inductive predicate `DomWins` accepts a position when Dominator owns a dominating set, branches over every legal Staller move, and selects a legal Dominator response. It excludes continued play from a Staller win. The proof checks initial ownership of empty sets and treats the final partial move using the same size rule.

| File | Checked declaration |
| --- | --- |
| `DomGraph.lean` | Defines the graph. Checks the neighbor sets, degrees, block index and connectivity. |
| `DomGame.lean` | Defines the game rules. `upper` proves the response strategy for arbitrary graphs with the specified degree bounds. |
| `DomSharp.lean` | `lower` excludes every subthreshold winning bias. `result` proves the exact least positive bias, both extremal degrees and connectivity for every `2 ≤ b ≤ D`. |
| `DomConsumer.lean` | Imports the exact statement and specializes the strict lower bound to `b=D=2` and `a=3`. |

The independent Rust replay computes complete optimal play from the empty position on the ten-cycle, the smallest displayed parameter specialization. It gives Staller wins at Dominator biases 1, 2 and 3, and a Dominator win at bias 4, with Staller bias 2. The finite replay checks the model on this input. The Lean proof covers all `b,D` in the statement.

## Literature and public status

- The publisher PDF, dated 22 October 2025, and arXiv v3 have the same SHA-256. Page 18 was visually checked for the prime on a_b', the bound `bΔ(G)` and `1 < b ≤ δ`. The finite move and threshold rules are in §1 and §2. [DMTCS 27(3), #19](https://doi.org/10.46298/dmtcs.15392) · [arXiv v3](https://arxiv.org/pdf/2503.11871v3)
- Bagdas, Clemens, Hamann and Mogge study the `(a,1)` biased case. They do not supply the `(a,b)` threshold sharpness beyond the Staller bias-one boundary. The fixed source discusses the bias-one boundary using odd paths. Clemens, Bergold, Hamann and Mogge examine winning times of positional games and related biased domination constructions. Führer et al. and Bagan et al. address minimum degree and computational complexity with single-vertex turns. The related Brešar et al. works on critical graphs and predomination do not state the selected threshold result. [Bagdas et al.](https://arxiv.org/pdf/2408.00529v1) · [Clemens et al.](https://arxiv.org/pdf/2509.05089v1) · [Führer et al.](https://arxiv.org/pdf/2606.04824v1) · [Bagan et al.](https://arxiv.org/pdf/2601.08562v1) · [Critical graphs](https://arxiv.org/pdf/2507.17646v1)
- ArXiv returned 19 records for the two subject phrases and 27 for the author and topic query. Crossref retrieved the published source and adjacent papers. The DataCite exact relation and title search returned the source preprint. OpenAlex, Semantic Scholar and Zenodo returned HTTP 429 on targeted lookups. The inspected results supplied no earlier complete settlement of Problem 1. Forward citation coverage remains incomplete. The GitHub combined issue and PR index with “Staller-start” found issue #44895 and an unrelated corona burning problem. The selected issue was open with zero comments and no linked proof in its timeline. Lean4Human returned no result for the exact arXiv ID. [Repository issue](https://github.com/the-omega-institute/trureturing/issues/44895)

## Reproduction and credit

The graph family was proposed by the GPT Pro seat credited in the
opening issue. The upper strategy comes from Proposition 3(iv) of the
source paper. Codex carried out the Lean formalization and independent
checking. In the module order above, compile each with Lean 4.35.0
using `--trust=0 -DwarningAsError=true` and replay each with
`leanchecker`. Use Mathlib commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`.

The independent C10 replay runs with `rustc --edition=2021 -O -D
warnings dom_replay.rs -o dom_replay && ./dom_replay`. This
contribution is released under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
