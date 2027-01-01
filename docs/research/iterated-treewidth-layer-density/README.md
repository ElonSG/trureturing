# Sharp edge density for two-layer width

For each integer d at least two, every finite simple graph of unstarred
two-layer width at most d has at most 2^(d−2) edges per vertex. The
supremum over nonempty graphs is exactly 2^(d−2). A family of complete
bipartite graphs approaches the bound. This answers the question after
Lemma 3.16 on whether exponential dependence is necessary.
[Fixed source, §3.5, page 25](https://arxiv.org/pdf/2612.04784v1#page=25)

The upper bound counts edges in consecutive two-layer windows and
charges every vertex at most twice. The base case of width two follows
from the complete graphs and vertex-deletion witnesses with an
edgeless remainder. At larger widths the same counting argument
handles component, window and vertex-deletion cases. For the matching
family keep one part of order 2^(d−2) and let the other part grow.
Repeatedly bisect the first part until the windows are stars.

`LayeringDensityTarget.lean` states the exact upper bound and rational
sharpness witness using the source's natural-index windows.
`LayeringDensity.lean` proves the statement as
`wishpool_target_verified`. Both files passed Lean 4.35.0 with
Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`,
`--trust=0` and `-DwarningAsError=true`. Independent
`leanchecker` replay passed for the solution.

Source credit goes to the authors of *Iterated Treewidth* for the
definition and Lemma 3.16. Codex contributed the strengthened proof,
formalization and independent verification. This contribution is
licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
