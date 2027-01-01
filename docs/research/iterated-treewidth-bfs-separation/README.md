# Two-layer width does not bound iterated BFS width

Both questions in Figure 5 of *Iterated Treewidth* have negative
answers. For every function f on the natural numbers a finite
connected graph violates the proposed inequality between the
unstarred parameters, and a finite connected graph violates the
starred version. The same family gives two-layer width at most four
and unbounded starred BFS width.

The construction places copies of an earlier graph along a spine.
Private paths of length four route each copy through its own spine
vertex. A three-layer labeling leaves forests in all consecutive
two-layer windows. For any rooted BFS, an intact copy away from the
root's block lies entirely in one layer and is isolated in the
corresponding window. A deletion spoils at most one intact block.
Deleting a spine vertex can also split a surviving run in two.
The proof tracks enough intact blocks to defeat both recursively
allowed operations.

`LayeringBfsSeparationTarget.lean` defines the exact pair of quantified
statements. `BfsWindowBridge.lean` proves them as
`wishpool_target_verified`. Strict Lean 4.35.0 compilation and
independent kernel replay passed with Mathlib commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`.

The definitions and questions are due to the authors of *Iterated
Treewidth*. Codex contributed the construction, proof, Lean
formalization and independent replay. This contribution is licensed
under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
[Fixed source, Figure 5](https://arxiv.org/pdf/2612.04784v1#page=33)
