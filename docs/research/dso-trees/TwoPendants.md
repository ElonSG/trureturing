# Two equal pendant paths force irrational energy

[Task 3](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-369710/mathdb-369710-solution.tex#L201-L202) asks about all trees with at least one edge.
The results here concern specific families. The general case remains unresolved here.
The [matrix definition](https://github.com/the-omega-institute/trureturing/blob/803357445a071f29150513487bfc470b5047451f/D5/S3/Combinatorics/Graph/DiminishedSomborEnergyRefutation.lean)
comes from F. Movahedi, [arXiv:2508.06531v1](https://arxiv.org/pdf/2508.06531v1#page=2).
The follow-up questions are due to Principia Math In Progress.


**Theorem.** Let a finite forest contain two disjoint pendant paths
of the same length $L\ge2$ attached to a common vertex $c$. Length counts
edges, including the one to $c$. Each path has one leaf and all its
internal vertices have degree two. There is no further condition on
the rest of the forest. Its diminished Sombor energy is irrational.

For instance, this covers any star with at least two rays when each edge
is replaced by a path of the same length of at least two. It also applies
if only two of the arms have that length. The whole tree need not be a path.

## Argument

Embed a vector on one arm and its negative on the other. The contributions
at $c$ cancel, and the other vertices receive zero outside the two arms.
After multiplying the matrix by $3\sqrt2$, the restriction is a tridiagonal
matrix with off-diagonal weights $\sqrt{10},3,\ldots,3$, reading from the
leaf towards $c$. The edge at $c$ contributes zero on this subspace.
The formula also works at $L=2$, when the only weight is $\sqrt{10}$.

Write $s_i$ for the positive eigenvalues of this scaled path block.
The original graph has eigenvalues $s_i/(3\sqrt2)$. In a forest a field
conjugation can only introduce edge signs, and these are removed by a
diagonal switch. If the graph energy were rational, a conjugation could
never turn a positive eigenvalue negative. Otherwise the signed sum
representing the energy would strictly decrease. As the $s_i^2$ form
the roots of a monic integral polynomial, their conjugates permute
them. Consequently the $s_i$ all transform with the sign of $\sqrt2$.

When $L$ is odd, $\sum_i s_i^2=10+9(L-2)$ is an odd integer, but
$\sum_i s_i$ would be a rational multiple of $\sqrt2$. Its square would
be even by integrality, while subtracting the sum of squares can only
change it by twice a rational algebraic integer. When $L=2m$,
$\prod_i s_i^2=10\cdot9^{m-1}$ has a single factor of five. The common
sign rule would force $\prod_i s_i$ to be rational or a rational
multiple of $\sqrt2$, contradicting that factor.

## Checked statement and replay

[Exact graph hypothesis](TwinArms.lean#L8-L13) ·
[Conjugation and arithmetic](ArmTransfer.lean#L529-L569) ·
[Embedding and conclusion](TwinArms.lean#L133-L191)

Use the same Lean 4.35.0 environment as the [path proof](README.md).
After building its dependencies through PathEnergy and setting LEAN_PATH
to contain this directory and the pinned upstream environment, run

~~~sh
set -eu
for unit in OneArm ArmTransfer TwinArms
do
  lean +leanprover/lean4:v4.35.0 -t0 -j2 -DwarningAsError=true -o "$unit.olean" "$unit.lean"
done
leanchecker +leanprover/lean4:v4.35.0 -v OneArm ArmTransfer TwinArms
~~~

The graph contributor extended the group's [path calculation](PathEnergy.lean)
to a single-ended block, adapted the positive conjugacy argument from
[TreeObstruction](TreeObstruction.lean) and [OddPathSpectrum](OddPathSpectrum.lean),
and formalized the antisymmetric embedding. The coordinator checked the
two parity branches, rebuilt all three modules and replayed them together.
Original work under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
