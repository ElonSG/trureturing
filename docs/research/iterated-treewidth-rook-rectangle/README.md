# Sharp rook-graph rectangles in tree-decompositions

For every positive integer n, every tree-decomposition of the rook graph
has a bag containing a coordinate rectangle whose two sides each have
size at least ceil(n/3). A four-node star decomposition gives the
matching upper bound for each n.

This answers the question following Figure 4 in §5.2 of *Iterated
Treewidth*. The lower bound uses one witness bag per row and column
clique, with coincident witnesses counted separately. A weighted tree
centroid and a partition of its branches give the rectangle. The upper
bound formalizes the paper's balanced three-class star construction.
[Fixed source, page 31](https://arxiv.org/pdf/2612.04784v1#page=31)

`RookRectangleTarget.lean` contains the target. The standalone solution
proves `rook_rectangle_one_third`, `rook_rectangle_sharp` and the
combined theorem `wishpool_target_verified`. Both files compiled with
Lean 4.35.0 and Mathlib commit
`56a005855ea17e0b0958f73ec801ae140b0a1679` under
`--trust=0 -DwarningAsError=true`. The solution also passed kernel replay
with `leanchecker`.

Codex contributed to the argument, Lean formalization and independent
checking. The posted contribution is licensed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
