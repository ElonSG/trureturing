# Integer diminished Sombor energy at order 45

This improves the upper bound for [Task 2 in the follow-up questions for MathDB 369710](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-369710/mathdb-369710-solution.tex#L199-L200).
Principia Math In Progress gave a 77-vertex graph of energy 72 in the same note.
The [matrix definition](https://github.com/the-omega-institute/trureturing/blob/803357445a071f29150513487bfc470b5047451f/D5/S3/Combinatorics/Graph/DiminishedSomborEnergyRefutation.lean)
comes from F. Movahedi, [arXiv:2508.06531v1](https://arxiv.org/pdf/2508.06531v1#page=2).

[Energy45.lean](Energy45.lean) exhibits a connected graph on 45 vertices
with an edge and energy exactly 40. It supplies an upper bound on the
least order. It makes no minimality claim.

Partition twenty left vertices into five classes of four. Give each class
four private neighbours on the right, each adjacent to the whole class.
Also add five vertices on the right, one per class, each adjacent to all
left vertices **outside** the named class. Every pair of left vertices
shares a neighbour, and all right degrees are positive.

The resulting degrees on the left are 8. On the right they are 4 or 16.
Each nonzero weight is $\sqrt5/3$. Let $B$ be the weighted incidence
block and $J_k$ the all-ones matrix of order $k$. There are eight
common neighbours within a left class, counting a row paired with itself,
and three for different classes. Hence

$$
BB^\top=\frac{5}{9}(5I_5+3J_5)\otimes J_4 .
$$

The two positive singular values are $20/3$ once and $10/3$ four times.
The symmetric block matrix therefore has energy $2(20+4\cdot10)/3=40$.
This example deliberately allows repeated neighbourhoods.

## Reproduce

Build the pinned matrix definition above with its original environment.
Set LEAN_PATH to include this directory, the original module root and
Mathlib dependencies for Lean 4.35.0. Then run

```sh
set -eu
for mod in Small45 Energy45
do
  lean --trust=0 -j2 -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done
leanchecker -v Small45 Energy45
```

The proof uses the trace argument from the
[odd example](https://github.com/ElonSG/trureturing/tree/ee142eaf2f6af6144036747c6e0acdc3edbdc4f6/docs/research/odd-diminished-sombor) with a different incidence matrix.
The Codex graph contributor developed this complement design and its Lean
proof. The coordinator checked the spectrum, recompiled the modules and
replayed the kernel. Original contributions are available under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
