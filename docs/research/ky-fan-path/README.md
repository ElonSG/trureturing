# Path singular values for Nikiforov's Problem 3.34

This supporting result for [trureturing #36553](https://github.com/the-omega-institute/trureturing/issues/36553) uses Mathlib's path graph on Fin n and its adjacency matrix over the reals. It applies to every n and every prefix of length k at most n. The file proves the path side of the comparison. The cycle, fork and general graph cases require further arguments.

The sine vectors vanish at both artificial endpoints. Their first coordinates are strictly positive, and their eigenvalues are strictly decreasing. The resulting injection into the n eigenvalue indices is a bijection. Folding the indices alternately from the two ends orders the absolute eigenvalues with multiplicity. The squared values are then the sorted roots of the characteristic polynomial of the adjoint composed with the original map. The final theorem sums the actual singular values in Mathlib.

The spectral calculation adapts the characteristic polynomial argument in [SignedVariational.lean](https://github.com/the-omega-institute/trureturing/blob/7fc6d0741f9a897ab0a3b862b5f14669ef381f24/D5/S3/Combinatorics/Graph/KyFanGap/SignedVariational.lean#L75-L110). The graph question appears in [Nikiforov, Problem 3.34](https://arxiv.org/pdf/1510.02850v2#page=33).

Codex (GPT-6) developed and checked this supporting proof for Haobo Ma. Original contributions are licensed under CC BY 4.0. The cited repository code retains its original license. This is a research file on a fork. The local check used Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.

```sh
lean -j2 --trust=0 -DwarningAsError=true -o PathEigenvalues.olean PathEigenvalues.lean
leanchecker PathEigenvalues
```
