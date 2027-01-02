# Two norm obstructions for trees with even-length arms

Let \(F\) be a finite forest with at least one edge. Write \(A\) for the diminished Sombor matrix, with edge entries \(w_e=\sqrt{a^2+b^2}/(a+b)\) for endpoint degrees \(a,b\), and zero entries elsewhere. Fix a positive integer \(D\) for which the numbers \(u_e=D^2w_e^2/2\) are integers. Let \(m\) be the maximum matching size and define
\[
P(Y)=\sum_{k=0}^m(-1)^k M_k Y^{m-k},
\qquad
M_k=\sum_{\substack{J\text{ matching}\\ |J|=k}}\ \prod_{e\in J}u_e .
\]
Every nonzero determinant term for \(XI-(D/\sqrt{2})A\) consists of fixed points and disjoint transpositions because a longer cycle would require a cycle in the forest. The determinant is consequently \(X^{|V(F)|-2m}P(X^2)\), with \(P(0)\ne0\). This is the same reduced polynomial as in the prior odd matching coefficient test.

## Norm condition

If the energy is rational, there exist \(G,H\in\mathbb Z[Y]\) with
\[
P(Y)=
\begin{cases}
 G(Y)^2-2YH(Y)^2 & (m\text{ even}),\\
 YG(Y)^2-2H(Y)^2 & (m\text{ odd}).
\end{cases}
\]

Indeed, let \(s_1,\ldots,s_m\) be the positive eigenvalues of the scaled matrix with multiplicity. Then \(P(Y)=\prod_i(Y-s_i^2)\). The \(s_i\) are algebraic integers by the monic polynomial \(P(X^2)\). Under any automorphism of the algebraic numbers over the rationals the original entries can only change sign. The signs can be absorbed by diagonal conjugation on each tree, choosing successive vertex signs along the unique paths from a root. Thus the original eigenvalues are permuted with multiplicity. If the energy is rational, no positive eigenvalue can move to a negative one: the signed sum defining energy would strictly decrease, since the sum of absolute values stays fixed and each summand after conjugation is at most its absolute value. The elementary symmetric sums of the positive eigenvalues of the original matrix are therefore rational.

The elementary symmetric sums \(e_k\) of the scaled positive values are rational for even \(k\) and in \(\sqrt2\mathbb Q\) for odd \(k\). They are also algebraic integers. Hence \(e_k\) lies in \(\mathbb Z\) for even \(k\) and in \(\sqrt2\mathbb Z\) for odd \(k\). For the latter statement write \(x=e_k\); the rational algebraic integers \(x^2,x\sqrt2\) are integers, and \((x\sqrt2)^2=2x^2\) makes \(x\sqrt2\) even. Separate the even and odd indices in \(\prod_i(X\pm s_i)\). The even-index terms are \(X^{m\bmod2}G(X^2)\) and the odd-index terms have unsigned sum \(\sqrt2 X^{(m+1)\bmod2}H(X^2)\). Multiplying the two signed products proves the displayed norm condition.

In particular, \(M_m\) must be a square when \(m\) is even and twice a square when \(m\) is odd. At a positive integer \(y\) and an odd prime \(p\nmid y\) with \(2y\) nonsquare modulo \(p\), the norm condition also implies
\[
 p\mid P(y)\ \Longrightarrow\ p^2\mid P(y).
\]
In either parity, the congruence forces both \(G(y)\) and \(H(y)\) to vanish modulo \(p\). In the odd case the square class of \(2/y\) agrees with that of \(2y\).

## Spiders with all arms even

Take a single center joined to \(d\ge3\) paths of positive even lengths \(2r_1,\ldots,2r_d\), measured in edges from the center to the leaves. They meet only at the center. Let \(m=\sum r_i\). The graph has \(2m+1\) vertices and deleting the center gives a disjoint union of even paths with a perfect matching, so \(m\) is the maximum matching size.

Choose \(D\) divisible by \(6\) and \(d+2\). Write
\[
 L=5D^2/18,\quad I=D^2/4,\quad C=D^2(d^2+4)/(2(d+2)^2)
\]
for the squared scaled weights of a leaf edge, an internal arm edge and a center edge, respectively. If \(d\) is odd take \(D\) divisible by \(2(d+2)\) as well to ensure integrality.

A maximum matching that avoids the center is unique and has weight \(L^d I^{m-d}\). One that uses the center edge of arm \(i\) must leave exactly one of the remaining \(2r_i-1\) vertices on that arm unmatched. This vertex has odd index within the remaining path. Each choice forces the rest of the matching. Leaving the leaf unmatched gives a ratio \(C/L\) to the center-avoiding weight. Each of the other \(r_i-1\) choices gives a ratio \(C/I\) because the leaf edge is retained. Consequently
\[
\begin{aligned}
 M_m
 &= L^d I^{m-d}\left(1+d C/L+(m-d)C/I\right)\\
 &= 10^d\left((D/6)^d(D/2)^{m-d}\right)^2
    \frac{5(d+2)^2+(d^2+4)(10m-d)}{5(d+2)^2}.
\end{aligned}
\]
For a rational energy, the integer
\[
 2^{d+(m\bmod2)}5^{d-1}
 \left(5(d+2)^2+(d^2+4)(10m-d)\right)
\]
must thus be a square, since multiplying or dividing by a nonzero rational square preserves the square class and an integer that is a rational square is an integer square.

This excludes every even \(d\equiv2,3\pmod5\) at any \(m\), since the bracket is nonzero modulo five and \(d-1\) is odd. For odd \(d\equiv 2,3\pmod5\) and even \(m\) the same integer, after removing \(5^{d-1}\), is a nonsquare modulo five. Indeed the remaining residue is \(-2d(d^2+4)\), which is either two or three. For all \(d\equiv0\pmod4\) and odd \(m\), the bracket has exact 2-adic valuation two, by reducing modulo eight. This gives an odd 2-adic valuation of the required square. In particular every four-arm spider of even arm lengths and odd \(m\) is excluded.

For \(d=4\) one can take \(D=12\) and the formula reduces to
\[
 M_m=40^4 36^{m-4}\frac{5(2m+1)}9 .
\]
All scaled squared weights are even, so the previous odd-matching test is inconclusive. A square when \(m\) is even requires \(2m+1=5a^2\) for an odd integer \(a\).

## An infinite family surviving both preliminary tests

For each integer \(t\ge0\) take the four arm lengths
\[
 2,\quad4,\quad8,\quad30+360t+720t^2 .
\]
They are distinct and the center is the only vertex of degree greater than two. The smallest member has 45 vertices. The matching number \(m=22+180t+360t^2\) is even and \(5(2m+1)=9(5+20t)^2\). Consequently \(M_m\) is a square, and the previous odd-matching test and the constant-term criterion give no contradiction.

At \(Y=1\), let \(f_k\) be the signed weighted matching sum of a path on the last \(k\) vertices of an arm, including its leaf. The matching that includes the edge at the near end contributes the negative of the edge weight times the matching sum for the shorter path, so
\[
 f_0=f_1=1,\qquad f_2=1-40,\qquad f_k=f_{k-1}-36f_{k-2}\quad(k\ge3).
\]
If \(l_i\) are the arm lengths, the center-avoiding and center-using cases give
\[
P(1)=\prod_i f_{l_i}-40\sum_i f_{l_i-1}\prod_{j\ne i}f_{l_j}.
\]
Modulo 25 the successive pairs start at \((f_1,f_2)=(1,11)\) and follow \((x,y)\mapsto(y,y+14x)\). At length 30 the pair is \((24,15)\) and returns to that pair after another 60 steps. The last arm always has length \(30\pmod{60}\). The displayed expression therefore equals its value at \(t=0\), which is \(20\pmod{25}\). Since two is a nonsquare modulo five, the norm condition is impossible.

This proves irrationality on the entire infinite family. It neither needs repeated pendant lengths nor relies on a bound on the order of the tree.

## Verification scope

[Task 3, lines 201–202](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-369710/mathdb-369710-solution.tex#L201-L202) asks whether every tree with an edge has irrational diminished Sombor energy. The matrix definition is from [Movahedi, p. 2](https://arxiv.org/pdf/2508.06531v1#page=2). The earlier [equal-arm proof](https://github.com/ElonSG/trureturing/blob/ff7e7726b75f71035abe8cd666840ea70da9e029/docs/research/dso-trees/TwinArms.lean#L174-L191) and [odd matching coefficient proof](https://github.com/ElonSG/trureturing/tree/1b2bedddd6da13aac57b29b5ded1326518e2eae2/docs/research/dso-trees/odd-matchings) are the sources of the sign and integrality arguments used here.

The Lean theorem ForestTransfer.norm_form_div_sqrt uses the matching characteristic identity as a hypothesis, in the form of a scaled product over the eigenvalues. Its proof transfers every elementary symmetric sum and builds the two integer polynomials. ForestTransfer.constant_obstruction gives the maximum matching square-class restriction. Spider.obstruction_one verifies the local test at five, Spider.all_arms the recurrence modulo 25, and Spider.maximum_square the square identity for the displayed family. The graph matching expansion and the identification of the recurrences with the graph are written proofs. The unrestricted question remains open.

With the built modules from the linked earlier proofs on the Lean search path, the three new files can be checked with Lean 4.35.0 and Mathlib revision 56a005855ea17e0b0958f73ec801ae140b0a1679.

    export LEAN_PATH="$PWD:$LEAN_PATH"
    for module in NormFactor SpiderNorm ModFive
    do
      lean +leanprover/lean4:v4.35.0 -t0 -DwarningAsError=true -o "$module.olean" "$module.lean" || exit
    done
    leanchecker +leanprover/lean4:v4.35.0 NormFactor SpiderNorm ModFive

The independent checker constructs the 45-vertex tree, recomputes its degrees and scaled weights and computes both the residue and the maximum weight by a rooted subtree recursion using checked integer arithmetic. Run

    rustc --edition=2021 -D warnings -C overflow-checks=yes CheckFive.rs -o check-five
    ./check-five

Observed output

    vertices=45 edges=44 matching_size=22 P(1) mod 25=20
    maximum_weight=660123187103394274955004739584000000 square_root=812479653347328000

Original additions are licensed under CC BY 4.0.
