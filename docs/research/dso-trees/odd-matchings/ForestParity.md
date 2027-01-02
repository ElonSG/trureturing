# Odd matching coefficients obstruct rational diminished Sombor energy

## Criterion

Let \(F\) be a finite simple forest with at least one edge. Its diminished Sombor matrix \(A\) has entry
\[
w_e=\frac{\sqrt{a^2+b^2}}{a+b}
\]
on an edge of endpoint degrees \(a,b\), and zero elsewhere. The energy is the sum of the absolute eigenvalues with multiplicity.

Choose any positive integer \(D\) such that
\[
u_e=\frac{D^2(a^2+b^2)}{2(a+b)^2}
\]
is an integer for every edge. For example, take the least common multiple of the denominators of the reduced fractions \(w_e^2/2\). One may reduce each exponent in this least common multiple to its ceiling half. Define \(F_*\) by keeping exactly the edges with \(u_e\) odd. Count them as edges of the original graph, retaining the original endpoint degrees in the weights.

**Theorem.** If \(F_*\) has an odd number of matchings of some odd size, the diminished Sombor energy of \(F\) is irrational. This includes matchings of size one, three and every larger odd size.

An equivalent test is that the ordinary matching generating function of \(F_*\) fails to be a square over the field with two elements. In that field a polynomial is a square precisely when its odd-degree coefficients all vanish.

## Proof

Scale to \(H=(D/\sqrt 2) A\), so the squared edge entries are \(u_e\). For a matching \(J\), put \(u(J)=\prod_{e\in J}u_e\). Write \(m\) for the matching number, \(n\) for the vertex count, and \(M_k=\sum_{|J|=k}u(J)\). The determinant expansion gives
\[
\det(XI-H)=X^{n-2m}P(X^2),\qquad
P(Y)=\sum_{k=0}^m(-1)^k M_kY^{m-k}\in\mathbb Z[Y].
\]
Indeed, the nonzero permutation terms consist of disjoint edge transpositions and fixed points. Any longer cycle would be a cycle in the forest. Each transposition contributes one negative sign and the square of its edge weight. The constant term of \(P\) is nonzero since all edge weights are positive. Its roots are \(s_1^2,\ldots,s_m^2\), where \(s_i\) are the positive eigenvalues of \(H\) with multiplicities. Each \(s_i\) is an algebraic integer.

Assume that the original energy is rational. In the original unscaled matrix, Galois automorphisms over the rationals can only change signs of entries, since the squared entries are rational. In a forest all such changes can be absorbed into a diagonal sign change by assigning the signs along the unique paths from a root of each component. This preserves the spectrum with multiplicity. Moreover, Galois conjugation cannot take a positive eigenvalue to a negative one. Otherwise the expression for the energy as a signed sum of eigenvalues would decrease strictly under that conjugation: the list of absolute values is unchanged, and at least one positive term would be sent to a strictly negative number. Rationality forbids such a decrease.

Consequently the elementary symmetric sums of the corresponding unscaled positive eigenvalues \(s_i\sqrt2/D\) are rational. This remains true for any submultiset whose squared scaled eigenvalues are exactly the roots of a monic integral polynomial, by the same positive-root selection argument. In particular, \(e_k(s)\in\sqrt2\,\mathbb Q\) for odd \(k\).

Put \(x=e_k(s)\). Both \(x\sqrt2\) and \(x^2\) are rational algebraic integers, hence ordinary integers. The identity \((x\sqrt2)^2=2x^2\) makes \(x\sqrt2\) an even integer, so \(x^2\) is twice an integer. On the other hand,
\[
x^2=e_k(s_1^2,\ldots,s_m^2)+2c=M_k+2c,
\]
where \(c\) is the sum of pair products from the distinct terms of \(e_k(s)\), taking each unordered pair once. It is an algebraic integer and is rational by the equation. Thus \(M_k\) is even. Its parity is exactly the parity of the number of size-\(k\) matchings of \(F_*\). This proves the obstruction.

## A third-coefficient family with unbounded degrees

Take any integer \(h\ge3\) and write \(b=2^h-3\). Start with two paths, one on four vertices and one on two. Prescribe degrees \(3,b,3,b\) and \(3,b\) in that order. Join the last vertex of the first path to the first vertex of the second by a path with two edges and a new internal vertex. At each of the six old vertices fill every remaining unit of prescribed degree with a pendant path of length at least two. Take different lengths at each vertex, so that no pair of equal-length pendant paths emanates from a common vertex.

For the simple choice of lengths two through one plus the number of needed paths at each vertex, the resulting tree has \(h=3\) example order forty-eight. The short joining path may be extended and the pendant lengths may be varied arbitrarily while retaining these restrictions.

Choose \(D=2^h\) times any odd common multiple of \(3,5,b+2\), or take the least common multiple of the actual endpoint sums. The only edges with odd \(u_e\) have endpoint degrees \(3,b\). Indeed their degree sum is \(2^h\), and \((9+b^2)/2\) is odd. Every other edge has degree sum among \(3,4,5,b+2\), with 2-adic valuation at most two. The parity graph consists precisely of a four-vertex path and a single edge, together with isolates. Its matching polynomial in ascending powers modulo two is
\[
(1+X+X^2)(1+X)=1+X^3.
\]
Thus the size-one test passes and the size-three test excludes every member. Their degrees are unbounded, and there is no repeated pair of equal pendant paths at a common vertex. The construction lies outside the path and subcubic cases.

A simpler family uses one vertex of degree \(2^h-1\) with one adjacent leaf and all other arms of pairwise distinct lengths at least two. For \(h\ge3\) the sole odd edge is the one directly to the leaf.

## Verification boundary

For any edge with integral squared weight, the scale D is even. Divide the endpoint degrees by their gcd. The reduced pair cannot be both even. If exactly one is odd, the sum of their squares is odd and the factor 2 in the denominator requires D even. If both are odd, the sum of squares is 2 modulo 4, while the square of their sum is divisible by 4. Again D must be even. With the integer parameter \(d=D/2\), the Lean scale is \(d\sqrt2=D/\sqrt2\). The two files EvenScale.lean and EdgeScale.lean prove this step and apply the earlier theorem to the scale used here.

The Lean theorem `ForestTransfer.irrational_of_odd_coeff_div_sqrt` takes the characteristic-polynomial identity as an explicit hypothesis in the form of a scaled product over the eigenvalues of the unscaled matrix, together with the forest hypothesis, a monic integer polynomial, a nonzero constant term, and the odd coefficient. It proves irrationality. Its proof obtains all positive square roots from the polynomial identity over the complex numbers, transports the elementary symmetric sums using the acyclic sign argument, and applies the integrality and parity lemma. The general determinant expansion identifying those coefficients as matching sums and the specific degree constructions above have written proofs.

The algebraic results, the characteristic-polynomial bridge and the scale conversion use Lean 4.35.0. To compile from a directory with the frozen graph definition, `OneArm` and its pinned path dependencies already compiled and on the Lean search path, run

```sh
export LEAN_PATH="$PWD:$LEAN_PATH"
for module in ForestParity ForestTransfer ForestCoeffs ForestBridge EvenScale EdgeScale
do
  lean +leanprover/lean4:v4.35.0 -t0 -DwarningAsError=true -o "$module.olean" "$module.lean" || exit
done
leanchecker +leanprover/lean4:v4.35.0 ForestParity ForestTransfer ForestCoeffs ForestBridge EvenScale EdgeScale
```

The separate finite witness checker uses a connectedness test, recomputes all endpoint degrees, tests the exact integer weights and enumerates subsets of the four odd edges. It checks the following five inputs. Reproduce with

```sh
rustc --edition 2021 -D warnings -C overflow-checks=yes MatchWitness.rs -o match-witness
./match-witness
```

Observed output
    h=3 b=5 n=48 edges=47 D=840 M1=0 M3=1
    h=4 b=13 n=260 edges=259 D=240 M1=0 M3=1
    h=5 b=29 n=1260 edges=1259 D=14880 M1=0 M3=1
    h=6 b=61 n=5564 edges=5563 D=20160 M1=0 M3=1
    h=7 b=125 n=23388 edges=23387 D=243840 M1=0 M3=1

## Relation to prior results

The original question is Task 3 in the follow-up to MathDB 369710, due to Principia Math In Progress. [Exact source, lines 201–202](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-369710/mathdb-369710-solution.tex#L201-L202)

The edge weights and energy definition are those of F. Movahedi. [arXiv:2508.06531v1, p. 2](https://arxiv.org/pdf/2508.06531v1#page=2)

The earlier path proof establishes the first-moment parity obstruction at scale \(3\sqrt2\). The equal-arm proof extends the Galois sign argument to spectra of a selected subspace, and treats products of all positive roots. Here the submultiset argument is extended to every elementary symmetric sum, at a freely chosen integer scale multiplying \(\sqrt2\). Source code in ForestTransfer adapts the published ArmTransfer proof. The earlier algebraic-integrality argument in PathSpectrum is also the basis of ForestParity. The new general coefficient criterion and the third-coefficient family use these results. [Path proof](https://github.com/ElonSG/trureturing/tree/d4206b78918b0981af5cb6ad249ccb9bf1102fe3/docs/research/dso-trees) · [ArmTransfer and TwinArms at the fixed revision](https://github.com/ElonSG/trureturing/tree/ff7e7726b75f71035abe8cd666840ea70da9e029/docs/research/dso-trees)

All six new files passed compilation with warnings denied and independent kernel replay. Mathlib revision: 56a005855ea17e0b0958f73ec801ae140b0a1679. The files rely on the graph definition and pinned path/arm dependencies listed above. The new irrationality theorem is conditional on the displayed scaled characteristic identity; its general forest matching expansion is supplied by the determinant proof. This result excludes the two stated infinite families and every forest with an odd matching coefficient after the indicated scaling. The general assertion that every tree with an edge has irrational energy remains open here.

The additional proof and verification files are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
