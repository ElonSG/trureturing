# An odd root obstruction for diminished Sombor energy

Let \(A\) be the diminished Sombor matrix of a tree with an edge, with entries \(\sqrt{a^2+b^2}/(a+b)\) on edges with endpoint degrees \(a,b\). Choose a positive integer \(D\) such that the squared edge weights of \(B=DA/\sqrt2\) are integers. Write
\[
\chi(X)=\det(XI-B)=X^zP(X^2),\qquad P\in\mathbb Z[Y],\quad P(0)\ne0.
\]
In the permutation expansion of the determinant only fixed points and disjoint transpositions can occur, since a longer cycle would give a cycle of the tree. The transpositions form a matching and each contributes the negative squared edge weight. Thus the exponents have one parity and removing the lowest power of \(X\) gives the displayed monic \(P\).

## The obstruction

The forest norm theorem in SpiderNorm.lean gives a necessary condition on \(P\) for rational energy. With \(m=\deg P\), one has
\[
P(Y)=Y^{m\bmod2}G(Y)^2-2Y^{(m+1)\bmod2}H(Y)^2
\quad\text{for }G,H\in\mathbb Z[Y].
\]
For any odd prime \(p\), if \(w\in\mathbb F_p\) and \(2w\) is nonsquare, then \(w\ne0\) and the multiplicity of \(w\) in the reduction of \(P\) is even. Indeed, in the even case the norm is \(G^2-2YH^2\), and in the odd case multiplying by \(Y\) gives \((YG)^2-2YH^2\) without changing the order at \(w\). If this difference vanishes at \(w\), both factors before squaring vanish there, since \(2w\) is nonsquare. Removing \((Y-w)^2\) and repeating gives the assertion. The same reasoning works over finite extensions.

## A criterion for arbitrary trees

For each edge \(e\), divide its degrees \(a,b\) by their greatest common divisor, obtaining \(a',b'\), and put \(s_e=a'+b'\). Take \(D=2\operatorname{lcm}_e s_e\). For an odd prime \(p\) with \(t=\max_e v_p(s_e)>0\), the only surviving edges modulo \(p\) are those with \(v_p(s_e)=t\). Their squared weights reduce to
\[
u_e=\left(\frac{(D/p^t)a'}{s_e/p^t}\right)^2
\quad\text{in }\mathbb F_p
\]
because \(a'\equiv-b'\pmod p\) and \(p\nmid a'b'\). These edges may be viewed as a subforest with all original vertices retained. If its nontrivial components are stars, each star \(S\) contributes one factor \(X^2-W_S\), where \(W_S=\sum_{e\in S}u_e\), and all remaining factors are powers of \(X\). This follows directly from the matching expansion since a star has no two disjoint edges.

Consequently the original tree has irrational energy if some \(w\) with \(2w\) nonsquare occurs an odd number of times among the \(W_S\). A single dominant star suffices. This criterion also applies when the original tree has multiple branching vertices. For example, take adjacent vertices of degrees \(5\) and \(3\), with all their other neighbors leaves. The reduced degree sums are \(8,6,4\), so at \(p=3\) the four edges from the vertex of degree \(5\) to leaves survive and have a common nonzero square weight. Their sum is \(1\) modulo \(3\), and \(2\) is nonsquare.

## Spiders with odd center degree

Let \(d\ge3\) be odd and consider a spider with \(d\) arms, each of length at least two. Use \(D=6(d+2)\), so the squared weights of the center edges, internal edges, and terminal edges respectively are
\[
C=18(d^2+4),\qquad I=9(d+2)^2,\qquad L=10(d+2)^2.
\]
If \(p>3\) divides \(d+2\), only the center star survives modulo \(p\). Its root is \(w=dC\), and \(2w\equiv-24^2\). Hence any such prime with \(p\equiv3\pmod4\) excludes rational energy.

The following two cases use \(p=3\).

- If \(3\nmid d+2\), only the \(d\) terminal edges survive. Their common squared weight is \(1\) modulo \(3\). The multiplicity of \(1\) in \(P\) is \(d\), which is odd.
- If \(9\mid d+2\), use \(D=2(d+2)\). Now only the center star survives. Each edge has squared weight \(2(d^2+4)\equiv1\), so its sum is \(d\equiv1\), again giving an odd multiplicity.

These arguments cover **every odd center degree \(d\equiv3\pmod4\)**. Indeed the remaining case \(3\mid d+2\), \(9\nmid d+2\) gives \((d+2)/3\equiv3\pmod4\). This quotient has a prime divisor congruent to three modulo four, since otherwise all its prime factors would be one modulo four. That prime cannot be three.

## An additional test for one odd arm

Suppose \(d\) is odd, exactly one arm has odd length at least three, and the other arms have even lengths. The tree has an even number of vertices. A perfect matching must match the center to the odd arm, leaving even paths on all arms. It is unique. Each remaining path contains its terminal edge, so the matching weight product is
\[
M=C L^d I^{m-1-d}.
\]
Since \(d\) is odd, the rational square class of \(M\) is \(5(d^2+4)\). By the constant coefficient of the norm identity, \(M\) must be a square if \(m\) is even and twice a square if \(m\) is odd. The latter is impossible by parity of the 2-adic valuation. In the even case, \(5(d^2+4)\) must be a square, so \(d^2+4=5a^2\) for an integer \(a\). In particular the test excludes all \(d\equiv0,\pm1\pmod5\). If the unique odd arm instead has length one, the square class is \(2(d^2+1)\) and odd \(m\) is impossible since \(d^2+1\) lies strictly between consecutive squares.

## Formal scope

DominantStar.lean proves the odd order argument for every prime, the spectral consequence under the reduced polynomial identity, the single-star consequence under its unreduced polynomial identity, and the arithmetic steps for the odd degree classification. The determinant and star reduction arguments above supply the identities on paper. The Lean theorems use the prior forest norm result in SpiderNorm.lean.

The question is Task 3 of the [original problem](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-369710/mathdb-369710-solution.tex#L201-L202). The matrix and energy definitions are from [Movahedi, p. 2](https://arxiv.org/pdf/2508.06531v1#page=2).

The [forest norm theorem](https://github.com/ElonSG/trureturing/blob/cdf1803a1928743d3b8cae4f5ca588b5e4d05f0b/docs/research/dso-trees/spider-norm/SpiderProof.md#L9-L26) and the [four-arm theorem](https://github.com/ElonSG/trureturing/blob/cdf1803a1928743d3b8cae4f5ca588b5e4d05f0b/docs/research/dso-trees/four-arms/FourArms.md) are the preceding results. Codex research agents developed and independently verified these extensions. Original additions in this directory are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
