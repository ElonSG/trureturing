# A counterexample to Addario-Berry and Crudele’s Conjecture 2

Take the degree tuples `d = (3,3,2,2,2,2,2,2,2)` and `d' = (4,2,2,2,2,2,2,2)`. Both have surplus two, zero entries equal to one and seven entries equal to two. Every entry of `d` is at most three. With uniform sampling from the respective labelled connected simple realization sets, the probability of diameter above three is (15/16) for `d` and (1) for `d'`. The conjectured inequality goes in the opposite direction. The counterexample tuples and an initial argument were preregistered in trureturing issue #45536. [Conjecture 2, arXiv v3, p. 4](https://arxiv.org/pdf/2507.10759v3#page=4) · [Preregistration](https://github.com/the-omega-institute/trureturing/issues/45536)

## Proof of strict tail reversal

For the tuple `d`, a graph of diameter at most three consists of three internally disjoint paths of lengths 3, 3 and 4 between its two degree-three vertices. Any pair of vertices belongs to a cycle formed by two of the paths. Each such cycle has length six or seven, so the pair is at distance at most three. This graph belongs to the finite realization set and has positive probability.

For `d'`, call the degree-four vertex the hub. Its four neighbors have degree one after the hub is deleted. The other three vertices retain degree two. The graph after deletion has seven vertices and five edges, so it is disconnected.

Suppose the original graph has diameter at most three. A walk of length at most three between two vertices that do not neighbor the hub cannot pass through the hub. The three nonneighbors must therefore lie in one component of the graph after deletion. Any other component contains only former hub neighbors, and each of its vertices has degree one. Choose an edge in such a component. Its endpoints are two distinct hub neighbors outside the component containing the three nonneighbors.

Fix one endpoint of that edge. Any walk of length at most three from it to one of the three nonneighbors must pass through the hub. It must consist of an edge to the hub, an edge to another hub neighbor, and an edge from that neighbor to the destination. The intermediate hub neighbor belongs to the same component as the destination, so it must be one of the other two hub neighbors. Each of those two vertices has only one edge after deletion. They cannot supply distinct edges to all three destinations. This proves the right-hand realization set has no graph of diameter at most three. It is nonempty because cycles of lengths three and six can share just the hub.

## Source checks

- Visual inspection of p. 4 in the 4 December 2025 arXiv v3 confirms the connected model `C_d`, the prime on the left of the comparison, and the degree cap on the unprimed tuple. The first two arXiv editions and Gabriel Crudele’s McGill MSc thesis use all simple graphs `G_d` for the analogous statement. The Lean claim follows v3. The stochastic-order convention is checked against the precursor’s upper-tail formulation. [v3](https://arxiv.org/pdf/2507.10759v3) · [v2](https://arxiv.org/pdf/2507.10759v2) · [Thesis, p. 8](https://doi.org/10.82308/7280) · [Addario-Berry–Donderwinkel, Corollary 11](https://arxiv.org/pdf/2201.11773v3)
- The author-name arXiv index returned 78 records. A query using prescribed degree sequences, diameter and stochastic domination returned 54 records. The closest subsequent texts checked were *Diameters and mixing times for giant components of random graphs with given degrees*, *What is The Probability That A Random Graph With A Given Degree Sequence is Connected?*, and *Diameters of random plane maps*. Their results address bounds on the diameter of components, probability of connectivity and random planar maps. The first explicitly cites the source in its bibliography. Crossref returned no matching journal edition in the exact-title results. DataCite located the McGill thesis. Exact-title or arXiv-ID searches returned no matches in MathOverflow and Zenodo. Citation requests to OpenAlex and Semantic Scholar returned HTTP 429, and OpenCitations returned HTTP 403. Forward citation coverage remains incomplete. [Giant components](https://arxiv.org/pdf/2605.16511v1) · [Connectivity](https://arxiv.org/pdf/2604.25725v1) · [Plane maps](https://arxiv.org/pdf/2612.48978v1)
- The recorded #45536 opening and public timeline had zero comments and one milestone event. An all-state combined issue and PR search with “diameter-order” identified that issue and no matching proof PR. The public Lean4Human catalogue query for `2507.10759` returned zero records and no next page. [Issue #45536](https://github.com/the-omega-institute/trureturing/issues/45536)

## Exact checks

| File | Declaration or result |
| --- | --- |
| `ABCGeometry.lean` | `near3_iff_dist` relates the short-walk predicate to Mathlib graph distance. `low_witness` gives the left-hand realization of diameter at most three. `high_witness` establishes nonemptiness of the primed realization set. |
| `ABCHub.lean` | `high_diameter` proves the structural lower bound for every connected labelled graph of the primed degree tuple. |
| `ABCRefutation.lean` | `refutation` targets the source statement over arbitrary positive degree tuples with even sums, preserving both nonempty supports, equal surplus, equal counts of degrees one and two, and the degree cap on the unprimed tuple. |
| `ABCConsumer.lean` | Imports the proof against an independently written full statement and the reversed inequality at threshold three. |
| `abc_replay.rs` | An independent search enumerates degree-constrained labelled simple graphs by each upper-triangular edge exactly once. BFS from every vertex supplies connectivity and diameter. |

The unprimed connected diameter counts at 3, 4, 5 and 6 are 2,520, 25,200, 7,560 and 5,040. The primed connected count is 2,520, all of diameter 4. The Lean proof verifies the strict tail comparison using the witness and the structural bound. The exact histogram is the result of the separate Rust run.

Lean 4.35.0 and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679` supply graph degree, graph distance, connectivity, and the edge and degree counts used here.

## Reproduction and credit

The original candidate and its structural argument are credited to
the GPT Pro seat described in #45536. Codex developed the structural
Lean proof and independently checked the labelled counts. The three
Lean modules compile in the order above under `--trust=0
-DwarningAsError=true` and replay with `leanchecker`. The separate
enumeration runs with `rustc --edition=2021 -O -D warnings
abc_replay.rs -o abc_replay && ./abc_replay`.

Original contributions in this packet are licensed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
