# Irrational diminished Sombor energy on some forests

[Task 3](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-369710/mathdb-369710-solution.tex#L201-L202) asks about all trees with at least one edge.
The results here concern specific families. The general case remains unresolved here.
The [matrix definition](https://github.com/the-omega-institute/trureturing/blob/803357445a071f29150513487bfc470b5047451f/D5/S3/Combinatorics/Graph/DiminishedSomborEnergyRefutation.lean)
comes from F. Movahedi, [arXiv:2508.06531v1](https://arxiv.org/pdf/2508.06531v1#page=2).
The follow-up questions are due to Principia Math In Progress.

## The spectral obstruction

Edges have positive square roots of rationals as weights. A conjugation
over the rationals can only change their signs. On a forest choose one
sign at each root and propagate it along the unique paths. The conjugated
matrix differs by conjugation with a diagonal matrix of signs. Its
eigenvalues therefore permute with multiplicity.

Suppose a positive irrational eigenvalue x has rational square. A conjugation
sends it to its negative. If the energy were rational, this conjugation would
preserve the energy written as a sum of eigenvalues with the original signs.
Each new signed term is at most the absolute value of its image, with strict
inequality at x. Summing contradicts permutation of the spectrum. See
[TreeObstruction](TreeObstruction.lean#L183-L233).

## Unconditional Lean results

- All stars with at least one edge have irrational energy. The square of the
  positive eigenvalue is $m(m^2+1)/(m+1)^2$ for $m$ leaves. The coprime
  factors $m$ and $m^2+1$ cannot both be squares.
- Two pendant arms of length two sharing a centre supply an antisymmetric
  eigenvector of positive eigenvalue $\sqrt5/3$. Any extra branches outside
  those arms are allowed in a forest.
- More generally let two different neighbours of a centre each have exactly
  $t>0$ further neighbours, all leaves. The antisymmetric eigenvector has
  positive eigenvalue $\sqrt{t((t+1)^2+1)}/(t+2)$. The formal theorem
  [bounded_star_clusters](SmallClusters.lean) excludes every $t$ not
  divisible by 3528. This includes arbitrarily large clusters.

## The remaining number-theoretic input

[TreeLjunggren](TreeLjunggren.lean) deduces the same conclusion for every
positive cluster size **assuming** Ljunggren's theorem on $x^2+1=2y^4$.
This named hypothesis is explicit. The 1942 theorem is restated by
[Brock, Elkies and Jordan](https://arxiv.org/pdf/1909.11214v2#page=18)
immediately before Theorem 6.7. Its positive solutions are (1,1) and
(239,13). No such hypothesis occurs in the preceding three files.

## Reproduction

Use the pinned graph dossier above and the same revision's Mathlib with Lean
4.35.0. Compile the original module in place. Make the current directory
and original module root available on LEAN_PATH.

```sh
set -eu
for mod in TreeObstruction TreeClusters SmallClusters TreeLjunggren
do
  lean --trust=0 -j2 -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done
leanchecker -v TreeObstruction TreeClusters SmallClusters TreeLjunggren
```

The Codex graph contributor developed the switching argument,
eigenvectors, modular tests and Ljunggren reduction. The coordinator
checked the sources and replayed the files. Original contributions
are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

## All paths with at least one edge

[AllPaths.lean](AllPaths.lean) proves that the diminished Sombor energy
of the path on $n$ vertices is irrational for every $n\ge 2$. Paths on
two and three vertices are stars. For $n\ge4$ multiply the matrix by
$3\sqrt2$. The new edge weights are $\sqrt{10}$ at both ends and 3
elsewhere. Write $s_i$ for its positive eigenvalues with multiplicity.
The nonzero eigenvalues occur in opposite pairs. The path determinant
recurrence gives a monic integer polynomial with roots $s_i^2$ and
$\sum s_i^2=9n-7$. Rational energy would imply $\sum s_i=q\sqrt2$
for some rational $q$.

* Even $n$. The sum is an algebraic integer, forcing $q$ to be an
  integer. Squaring the sum and subtracting $9n-7$ leaves an odd integer
  which is twice an algebraic integer. This is impossible.
* Odd $n=2m+1$. Every conjugation permutes the squared roots.
  It preserves or negates the sum, so equality in the triangle
  inequality forces one common sign for all positive roots. Their
  product is rational or a rational multiple of $\sqrt2$. But the
  maximum matching recurrence gives
  $\prod_i s_i^2=20\cdot9^{m-2}(5m+4)$, with exactly one factor of 5.
  Neither type of product can have this square.

The path proof uses the star theorem for the two small cases. It has no
Ljunggren hypothesis. The general question about trees remains open here.
The spectral decomposition and path weights were developed in parallel
with the recurrence, parity and conjugation arguments. The coordinator
assembled and checked the full statement over the original matrix.

For the path result alone use the same pinned environment as above.

```sh
set -eu
mods="TreeObstruction PathSpectrum OddPathSpectrum Jacobi WeightedRoots MaxMatch MatchPolynomial PathWeights PathDecomposition TraceBand PathEnergy AllPaths"
for mod in $mods
do
  lean --trust=0 -j2 -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done
leanchecker -v $mods
```

## A restriction on the twin-free question

[Task 5](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-369710/mathdb-369710-solution.tex#L205-L207) asks for a connected simple graph of positive integral
energy with all open neighbourhoods distinct. The theorem
[SomborSemiregular.irrational_biregular](Biregular.lean) rules out every
nonempty edge set having the same unordered endpoint degree pair $\{a,b\}$
on every edge. Isolated vertices and the case $a=b$ are allowed. No
hypothesis about twins is needed. Multiple degree pairs are still possible.

Write $w=\sqrt{a^2+b^2}/(a+b)$. The matrix is $w$ times the adjacency
matrix. The vector with entries $\sqrt{d_v}$ witnesses the adjacency
eigenvalue $\sqrt{ab}$. Now $ab(a^2+b^2)$ cannot be a square. Dividing out
the common divisor changes it by a fourth power, and in the coprime case
$a,b,a^2+b^2$ are pairwise coprime. Three squares would produce a solution
to $x^4+y^4=z^2$ with both summands positive, contradicting Fermat's
descent theorem (Mathlib, `not_fermat_42`).

Thus the positive weighted eigenvalue $w\sqrt{ab}$ is irrational with
rational square. A conjugation reverses its sign and permutes the weighted
spectrum up to a common sign, since $w^2$ is rational. Giving every term
its original sign before conjugation makes the new sum strictly smaller
than the energy. Rational energy would be fixed, a contradiction.

The graph contributor developed the Lean argument using the earlier
spectral obstruction. The coordinator checked the hypotheses, rebuilt
the module and replayed it. With the same imports and environment, run

```sh
lean --trust=0 -j2 -DwarningAsError=true -o Biregular.olean Biregular.lean
leanchecker -v Biregular
```
