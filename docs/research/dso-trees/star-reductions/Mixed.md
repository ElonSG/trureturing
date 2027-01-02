# Mixed arms at an odd-degree center

Let \(d\ge3\) be odd. A spider consists of \(d\) paths meeting at a common center and otherwise disjoint. Let \(r\) paths have length one, \(b=d-r\) have lengths \(\ell_i\ge2\), and \(j=\#\{i:\ell_i=2\}\). We allow \(r=0\), but the discussion concerns \(r\ge1\). The all-leaf star has energy \(2\sqrt{d(d^2+1)}/(d+1)\), which is irrational because \(d\) and \(d^2+1\) are coprime and the latter lies between consecutive squares.

For the diminished Sombor matrix \(A\), put \(B=DA/\sqrt2\), so each edge with endpoint degrees \(a,c\) has squared weight
\[
u_e=\frac{D^2(a^2+c^2)}{2(a+c)^2}.
\]
Use a positive integral \(D\) with all \(u_e\) integral. Let \(M(t)=\sum_Jt^{|J|}\prod_{e\in J}u_e\) over matchings. The determinant expansion gives \(\chi(X)=X^nM(-X^{-2})=X^zP(X^2)\), with \(P\) monic integral, \(P(0)\ne0\), and \(m=\deg P\). Equivalently \(P(Y)=Y^m M(-1/Y)\). The forest norm condition for rational energy is
\[
P(Y)=Y^{m\bmod2}G(Y)^2-2Y^{(m+1)\bmod2}H(Y)^2
\quad (G,H\in\mathbb Z[Y]).
\]
Thus \(M\bmod2\) must be a square. At any odd prime, even over a finite field extension, every root \(w\) of \(P\) for which \(2w\) is nonsquare must have even multiplicity. Indeed, after multiplying by \(Y\) if \(m\) is odd, the norm has the form \(U^2-2YV^2\). Vanishing at \(w\) forces \(U(w)=V(w)=0\), and one removes the common factor \((Y-w)^2\) repeatedly. Since \(w\ne0\), this has the same multiplicity as the root \(-1/w\) of \(M\).

## Reduction modulo three

Take \(D=6(d+1)(d+2)\) if \(d\equiv0\pmod3\), and \(D=2(d+1)(d+2)\) otherwise. Use \(C'\) for a direct leaf edge, \(C\) for the center edge of a longer arm, \(I\) for an internal edge, and \(L\) for its terminal edge. These are squared weights. Substituting the four degree pairs \((d,1),(d,2),(2,2),(2,1)\) gives
\[
 C'=\frac{D^2(d^2+1)}{2(d+1)^2},\qquad
 C=\frac{D^2(d^2+4)}{2(d+2)^2},\qquad
 I=\frac{D^2}{4},\qquad
 L=\frac{5D^2}{18}.
\]
The reductions, taken only after cancellation over the integers, are
\[
\begin{array}{c|c|c}
\text{condition}&v_3(D)&(C',C,I,L)\bmod3\\ \hline
d\equiv0 & 1 &(0,0,0,1)\\
d+2=3v & 1+v_3(v)&(0,1,0,v^2)\\
d+1=3v & 1+v_3(v)&(1,0,0,v^2)
\end{array}
\]
The term \(v^2\) reduces to one if \(3\nmid v\), and to zero otherwise.

Write \(B_1=1+t\). When \(d\equiv0\), the surviving edges are \(b\) disjoint terminal edges. When \(d\equiv2\), the direct leaf star also survives, and the terminal edges survive precisely for \(3\nmid v\). When \(d\equiv1\) and \(3\mid v\), the surviving edges form a star with \(b\) edges. These give the following table. The last column is the multiplicity at \(Y=1\) of \(P\bmod3\), equivalently the multiplicity at \(t=-1\) of \(M\bmod3\).
\[
\begin{array}{c|c|c}
\text{condition}&M(t)\bmod3&\text{multiplicity}\\ \hline
d\equiv0 & B_1^b & b\\
d+1=3v,\ 3\mid v &1+rt &[r\equiv1]\\
d+1=3v,\ 3\nmid v &(1+rt)B_1^b &b+[r\equiv1]\\
d+2=3v,\ 3\mid v &1+bt &[b\equiv1]\\
d+2=3v,\ 3\nmid v,\ b>0 &B_1^{b-1}(B_1^2-rtB_1-jt^2)
 &b-1+[j\equiv0](1+[r\equiv0])
\end{array}
\]
The brackets are indicators of congruences modulo three. For the final row, the direct leaves are isolated and each longer arm contributes one terminal edge if its center edge is unused. If a center edge is used, the terminal edge of that arm remains available exactly when \(\ell_i>2\). This gives
\[
M=B_1^b+t\{(b-j)B_1^b+jB_1^{b-1}\}
=B_1^{b-1}(B_1^2-rtB_1-jt^2)
\]
where the last equality uses \(b\equiv1-r\). In the equivalent spectral variable \(R=X^2-1,\ u=\sum_i(\ell_i-2)\), this reads
\[
X\chi=X^{u+r}R^{b-1}(R^2+rR-j).
\]
An odd entry in the multiplicity column excludes rational energy since \(2\) is nonsquare in \(\mathbb F_3\).

There are two more exclusions in the final row. If \((r,j)\equiv(0,2)\) or \((1,1)\), the factor in \(Y=X^2\) is respectively \(Y^2+Y+2\) or \(Y^2+2Y+2\). Both are irreducible over \(\mathbb F_3\). Their roots \(\alpha\) in \(\mathbb F_9\) are simple and distinct from zero and one. The norm of \(2\alpha\) down to \(\mathbb F_3\) is \(2^2\cdot2=2\), so \(2\alpha\) is nonsquare. This too contradicts the norm condition.

## Reduction modulo two

Use half the scale just chosen, which still gives integral squared weights for odd \(d\). Put \(s=v_2(d+1)\). A direct leaf edge has odd squared weight because \(d^2+1\equiv2\pmod8\). The other center edges and terminal edges have even squared weight. An internal edge has odd squared weight precisely for \(s=1\). Hence for \(s\ge2\), \(M\bmod2=1+rt\), excluding odd \(r\).

For \(s=1\) the other surviving components are paths on \(\ell_i-1\) vertices, with matching generating functions \(f_{\ell_i-1}\). Here \(f_0=f_1=1\), \(f_n=f_{n-1}+tf_{n-2}\). The direct star contributes \(1+rt\), equivalent to one additional \(f_2\) when \(r\) is odd. Over \(\mathbb F_2\), for every \(l\ge1\),
\[
 f_{l-1}\!\left(\frac{x}{(1+x)^2}\right)=\frac{1+x^l}{(1+x)^l}.
\]
This follows from the recurrence and the first two values. Let the list of \(l\)'s consist of the longer lengths and, for odd \(r\), one extra \(3\). If their product of \(f_{l-1}\)'s is square, then
\[
 (1+x)^{\sum l}\prod_l(1+x^l)
\]
is square in \(\mathbb F_2(x)\), hence also in \(\mathbb F_2[x]\) by unique factorization. Its linear coefficient forces \(\sum l\) even since each \(l\ge2\). Removing the even powers and all pairs of identical factors leaves a product over the odd lengths occurring an odd number of times. If this list is nonempty, the smallest remaining length gives an odd exponent with coefficient one, which is impossible for a square. Conversely all even lengths give squares by \(f_{2h-1}=f_{h-1}^2\) in characteristic two, which follows by the recurrence or the substitution. Pairing the other factors suffices.

Thus when \(d\equiv1\pmod4\), rational energy requires each odd length at least five to occur an even number of times, and the number of arms of length three to have the same parity as \(r\).

## Additional odd primes

For \(p>3\) dividing \(d+1\), reduction at the original scale leaves only direct leaf edges. Their common squared weight is a nonzero square modulo \(p\), since \(d\equiv-1\) and \(d^2+1\equiv2\). For \(p>3\) dividing \(d+2\), the analogous surviving edges are the \(b\) center edges, with common squared weight a nonzero square since \(d^2+4\equiv8\). The star has just one nonzero squared root whenever its weight sum is nonzero. Thus any such prime with \(2r\) nonsquare in the first case, or \(2b\) nonsquare in the second case, excludes rational energy.

For example \(d=17,r=4\), with thirteen arms of length two, passes the binary test. Here \(v_3(d+1)=2\), so the ternary multiplicity is one and excludes it. To see a separate use of the larger primes, take \(d=17,r=6\), with eleven arms of length two. The binary test gives a square and the ternary multiplicity is zero, but \(p=19\mid d+2\) gives \(2b=22\equiv3\), a nonsquare modulo \(19\).

## Verification

Mixed.lean proves the three rows of the weight table, the reduction of the terminal weight, and the last-row spectral polynomial identity for arbitrary lists of arm lengths at least two. The identity is expressed in the reduced variable with arm lengths specified by their excess above two. The other matching expansions and the arithmetic tests are justified above. The forest norm theorem and odd-root obstruction are in SpiderNorm.lean and DominantStar.lean.

VerifyMixed.rs independently constructs the graph, recomputes endpoint degrees and integer weights, and uses a rooted matching recursion to check both reductions and the multiplicity at one. Its 28,494 inputs use odd \(3\le d\le37\), every \(1\le r\le d\), every \(0\le j\le d-r\), and six cyclic shifts of lengths three through eight for the remaining arms. These are test inputs and may repeat. The binary obstruction holds on 19,842 inputs, the ternary multiplicity test on 13,224, and their union on 24,263. These counts omit the extension and higher-prime tests. The checker can be built with

    rustc --edition=2021 -D warnings -C overflow-checks=yes -O VerifyMixed.rs -o verify-mixed
    ./verify-mixed

The question is Task 3 of the [original problem](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-369710/mathdb-369710-solution.tex#L201-L202). The definitions are from [Movahedi, p. 2](https://arxiv.org/pdf/2508.06531v1#page=2).

The [forest norm theorem](https://github.com/ElonSG/trureturing/blob/cdf1803a1928743d3b8cae4f5ca588b5e4d05f0b/docs/research/dso-trees/spider-norm/SpiderProof.md#L9-L26) and the [four-arm theorem](https://github.com/ElonSG/trureturing/blob/cdf1803a1928743d3b8cae4f5ca588b5e4d05f0b/docs/research/dso-trees/four-arms/FourArms.md) are the preceding results. Codex research agents developed and independently verified these extensions. Original additions in this directory are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
