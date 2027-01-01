# Three colours suffice for unbounded single-layer BFS width

For every natural number d there is a finite connected simple graph with a
proper three-colouring and with both bfs₁* and bfs₁ greater than d.
This answers the two bounded-chromatic-number questions in Table 2 of
[Iterated Treewidth](https://arxiv.org/pdf/2612.04784v1#page=10).
The definitions use §1.2 including vertex deletion and recursion over
components. Lemma 3.11 gives bounded values for bipartite graphs.
No conclusion about excluded odd minors is used or asserted.

## Proof

Start with a single vertex. To build G(n+1), take a path of 2^(n+1)−1
hubs. At each hub place a disjoint copy of G(n) and join every vertex of
that copy to its hub by a private four-edge path. A block consists of
the hub, its copy and the internal vertices of its paths.

Alternate colours 0 and 1 on the hubs and keep the old colours on each
copy. Going from an old vertex to its hub, use an element of {0,1}
different from the old colour, then 2, then the opposite of the hub
colour in {0,1}. Thus the recursion uses at most three colours.

Induct on the budget d. If a connected graph built around H retains
a run of at least 2^(d+1)−1 intact blocks linked by their surviving
intermediate hubs, and H has no starred certificate of budget less
than d, the run excludes budget d. For d=0 a hub and a nonadjacent
old vertex rule out a clique. For d>0 use the component containing
the run. A deletion spoils at most one block. Deleting a hub can split
the run, but one side retains at least 2^d−1 blocks. The induction
hypothesis applies inside the remaining graph, even with extra vertices.

For a BFS step choose an intact block different from the root block.
All paths from the root to its old copy pass through that block's hub.
Every old vertex is exactly four steps from this hub. All external
neighbours of the copy lie one layer earlier. Thus a single distance
layer contains the old copy as a whole component. Recursing on this
layer would give H a forbidden certificate of budget d−1.
This proves the run claim. Starting with G(d+1) gives the desired
starred bound. Every unstarred certificate supplies a starred one.

## Verification and credit

In BfsOne.lean the theorem table_two_chromatic quantifies over arbitrary
budgets. Its two inductive predicates express upper bounds. The two
negations exclude both budgets for the same graph. Lean 4.35.0 and
Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679 were used with
lean -j2 --trust=0 -DwarningAsError=true -o BfsOne.olean BfsOne.lean
and leanchecker BfsOne. Both exited 0. The axiom report contains only
propext, Classical.choice and Quot.sound.

The graph family and the deletion argument are adapted from the
[earlier Figure 5 proof](https://github.com/ElonSG/trureturing/blob/13c4eef7a7526f23bb0cadafbe2740c8321e54c9/docs/research/iterated-treewidth-bfs-separation/BfsWindowBridge.lean)
by the same contributor. Codex adapted the certificates and isolation
argument to single layers, supplied the proper colouring and checked
the combined result. Original contributions and the adaptation are
licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
