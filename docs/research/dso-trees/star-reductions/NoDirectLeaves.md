# Diminished Sombor energy of four-arm spiders without a direct leaf

Consider a tree formed by joining four paths at a common endpoint, with lengths \(\ell_i\ge2\) measured in edges. Its diminished Sombor energy is irrational for every such choice of lengths. This covers mixed parities and the case of four lengths equal to two.

Let \(A\) be the real symmetric matrix with entries \(w_{uv}=\sqrt{a^2+b^2}/(a+b)\) on edges of endpoint degrees \(a,b\), and zero elsewhere. Write \(E=\sum_\lambda|\lambda|\) for its energy, counting eigenvalues with multiplicities. Set \(B=6A/\sqrt2\). The squared entries of \(B\) are \(10\) on the center and terminal edges and \(9\) on internal edges of an arm.

## Matching expansion

Write \(\chi(X)=\det(XI-B)\). Every nonzero determinant term comes from a permutation whose cycles have length at most two, since a longer cycle would give a cycle in the tree. Its transpositions form a matching. Each transposition contributes the negative squared entry and each fixed point contributes \(X\). Thus \(\chi\) is monic over \(\mathbb Z\) and all its powers of \(X\) have the parity of the vertex count.

Let \(p_k\) be the corresponding matching polynomial for the last \(k\) vertices of an arm, keeping the original edge weights. Splitting according to whether the first vertex is matched gives
\[
p_0=1,\quad p_1=X,\quad p_2=X^2-10,\qquad
p_{k+3}=Xp_{k+2}-9p_{k+1}\quad(k\ge0).
\]
The center is unmatched or matched on exactly one arm, so
\[
\chi=X\prod_i p_{\ell_i}-10\sum_i p_{\ell_i-1}\prod_{h\ne i}p_{\ell_h}.
\]
This is the identity called \(\mathtt{hc}\) in the Lean theorem \(\mathtt{SpiderThree.irrational\_of\_matching}\), by the spectral theorem for the symmetric matrix \(B\).

## Consequence of rational energy

Write \(\chi=X^dP(X^2)\) by removing the lowest nonzero power \(X^d\) and using the parity of the exponents. Then \(P\) is monic over \(\mathbb Z\), \(P(0)\ne0\), and \(P(Y)=\prod_{i=1}^m(Y-s_i^2)\), where \(s_i\) are the positive eigenvalues of \(B\) with multiplicities. The spectrum is symmetric about zero by bipartiteness.

Suppose \(E\) is rational. Any automorphism of the algebraic numbers over the rationals sends the entries of \(A\) to themselves up to signs. On a tree those signs can be absorbed by conjugation by a diagonal matrix of vertex signs, chosen successively away from the root. Hence the automorphism permutes the spectrum of \(A\). The sum of the positive eigenvalues of \(A\) is \(E/2\), which is fixed. If any positive eigenvalue became negative, the sum of the images would strictly decrease, as the original positive eigenvalues form the largest \(m\) eigenvalues and the images are a submultiset of the same size. The positive multiset is therefore invariant, so its elementary symmetric functions are rational.

Scaling by \(6/\sqrt2\) shows that the elementary symmetric functions of the \(s_i\) lie in \(\mathbb Q\) for even indices and in \(\sqrt2\mathbb Q\) for odd indices. They are algebraic integers since the \(s_i\) are roots of the monic integral polynomial \(\chi\). The even-index functions are integers. For an odd-index function \(x\), both \(x^2\) and \(\sqrt2x\) are rational algebraic integers. Thus \(\sqrt2x\) is an integer whose square is even, so \(x\in\sqrt2\mathbb Z\). Splitting the elementary symmetric expansion into even and odd indices yields integral polynomials \(G,H\) with
\[
\prod_i(X\pm s_i)=X^{m\bmod2}G(X^2)\ \pm\ \sqrt2\,X^{(m+1)\bmod2}H(X^2).
\]
Multiplying gives
\[
P(Y)=Y^{m\bmod2}G(Y)^2-2Y^{(m+1)\bmod2}H(Y)^2.
\]
In particular, modulo three, \(P(X^2)\) is a sum of two squares.

## Odd multiplicity at one

Work in \(\mathbb F_3[X]\). Put \(R=X^2-1\), \(k_i=\ell_i-2\), \(u=\sum_i k_i\) and \(j=\#\{i:k_i=0\}\), with \(j\) reduced modulo three in polynomial expressions. The arm recurrence gives
\[
p_{\ell_i}=X^{k_i}R,\qquad Xp_{\ell_i-1}=X^{k_i}(R+\mathbf1_{k_i=0}).
\]
Substitution into the matching expansion gives
\[
X\chi=X^uR^3\big((X^2-4)R-j\big)=X^uR^3(R^2-j).
\]
The factor \(R\) has a simple root at one, so \(X\chi\) has multiplicity five there if \(j=0\) in the field, and three otherwise. Multiplying by \(X^{d+1}\) preserves this multiplicity. Yet
\[
X^{d+1}X\chi=X^{2(d+1)}P(X^2)
\]
is a sum of two squares. In \(\mathbb F_3\) the only solution of \(a^2+b^2=0\) is \(a=b=0\). If the sum of two polynomial squares vanishes at one, both summands before squaring are divisible by \(X-1\). Removing \((X-1)^2\) repeatedly proves that the multiplicity of any such root is even. This contradiction proves the claim.

## Formal scope

The certificate uses the earlier forest norm theorem in SpiderNorm.lean. ModThree.lean proves the odd multiplicity obstruction, ArmReduction.lean proves the matching polynomial reduction and derives the contradiction, and Reduction.lean constructs the reduced integral polynomial from monicity and parity. The final Lean statement assumes the scaled spectral product equals the displayed matching expansion and that there is an edge of degrees four and two in an acyclic graph. The determinant argument above supplies the spectral identity on paper.

The question is Task 3 of the [original problem](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-369710/mathdb-369710-solution.tex#L201-L202). The weight and energy definitions are given in [Movahedi, arXiv:2508.06531v1, p. 2](https://arxiv.org/pdf/2508.06531v1).

The [forest norm theorem](https://github.com/ElonSG/trureturing/blob/cdf1803a1928743d3b8cae4f5ca588b5e4d05f0b/docs/research/dso-trees/spider-norm/SpiderProof.md#L9-L26) and the [four-arm theorem](https://github.com/ElonSG/trureturing/blob/cdf1803a1928743d3b8cae4f5ca588b5e4d05f0b/docs/research/dso-trees/four-arms/FourArms.md) are the preceding results. Codex research agents developed and independently verified these extensions. Original additions in this directory are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
