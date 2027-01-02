# Two longer arms with direct leaves

Let \(d\ge3\) be the degree of a spider's center. Suppose \(r=d-2\) arms have length one, and the other two have distinct lengths \(2\le n_1<n_2\). Its diminished Sombor energy is irrational. Lengths count edges from the center.

## Necessary identity

At scale \(6A/\sqrt2\), with \(A\) the diminished Sombor matrix, the squared weights on the center edges of the two arms, their internal edges, and terminal edges are
\[
 C=\frac{18(d^2+4)}{(d+2)^2},\qquad I=9,\qquad L=10.
\]
The total squared weight of the direct leaves is \(R=18r(d^2+1)/(d+1)^2\). Write \(M(t)=\sum_j M_jt^j\) for the weighted matching polynomial, and \(m=1+\lfloor n_1/2\rfloor+\lfloor n_2/2\rfloor\) for its degree. A maximum matching can always choose a direct leaf and then two maximum matchings on the longer arms. No matching uses two edges of the center.

By the forest norm theorem, rational energy implies
\[
 M(t)=U(t)^2+2tV(t)^2,\qquad M_m\sim 2^{m\bmod2},
\tag{1}
\]
where \(U,V\in\mathbb Q[t]\) and \(\sim\) means equality of rational square classes. Indeed the characteristic determinant of a forest has only fixed points and disjoint transpositions, giving \(X^N M(-X^{-2})\), where \(N\) counts vertices. Reverse the reduced norm identity at an integral scale \(D\) by setting \(Y=-1/t\) and multiplying by \((-t)^m\). Then rescale \(t\) by \(1/(D/6)^2\). At each integral scale the two polynomials in (1) are integral. The same is true at two whenever an odd scaling factor clears the denominators. At \(Y\neq0\), the first identity gives \(M(-1/Y)=U(-1/Y)^2-(2/Y)V(-1/Y)^2\). In particular a simple nonzero root in a local field requires \(2Y\) to be square there. Otherwise both terms before squaring vanish, contradicting simplicity by differentiation.

## Ternary reduction to one critical case

For an arm on \(n\) vertices let \(p_n(X)\) be its matching characteristic polynomial. The first terms are \(p_1=X\), \(p_2=X^2-10\), and \(p_n=Xp_{n-1}-9p_{n-2}\) for \(n\ge3\). Put \(q=1-\lambda/9\), \(w=1-q\), \(u=1/w\), \(Y=u(1+\lambda)^2\). The recurrence has the solution
\[
 p_n(X)=u^{n/2}f_n/(1-\lambda),\qquad
 f_n=q+\lambda^{n-1}w(1-81w),\qquad X=\sqrt u(1+\lambda).
\]
This follows by checking the first two terms and using the two recurrence roots \(\sqrt u,\lambda\sqrt u\). Set \(T=1-R/Y\), \(\rho=C/[u(1+\lambda)]\), \(\kappa=\rho/9\), \(h=n_1-1\), \(l=n_2-1\), \(a_i=w^{n_i}(1-81w)\). Splitting at the center gives
\[
 M(-1/Y)=\frac{N(q)}{(1-\lambda)^2(1+\lambda)^{n_1+n_2}},
\]
where
\[
\begin{split}
 N(q)&=T f_{n_1}f_{n_2}-\rho(f_{n_1-1}f_{n_2}+f_{n_2-1}f_{n_1})\\
 &=(T-2\rho)q^2+(T-\rho-\kappa/w)q(9^h a_1+9^l a_2)
      +(T-2\kappa/w)9^{h+l}a_1a_2 .
\end{split}
\tag{2}
\]
For \(q\equiv0\pmod3\) the denominator is a unit and \(Y\equiv1\pmod3\). Every nonzero \(N(q)\) must have even valuation at three, since the two squares in (1) cannot cancel at equal valuation when \(2/Y\equiv2\). In the following substitutions, after division by the specified powers of three, a simple root modulo three yields valuation one of the normalized expression by varying the argument modulo nine. This uses the first-order Taylor expansion of a rational function with unit denominator; its derivative at the simple root is a unit. If the removed valuation is odd, we can instead use any nonzero value of the reduction.

If \(d\equiv0\pmod3\), \(T\equiv1\), \(\kappa\equiv2\). Substituting \(q=9^hz\) and dividing by \(9^{2h}\) gives \(z(z-1)\) modulo three. If \(d\equiv1\pmod3\), \(T\) is a unit and \(\kappa\) has negative even valuation \(-2v_3(d+2)\). Substituting \(q=9^lz\) and dividing by \(9^{h+l}\) and by \(3^{v_3(\kappa)}\) gives \(-\kappa_*(z+2)\), where \(\kappa_*\) is the unit part. Both have simple roots.

If \(d\equiv2\pmod3\) and \(e=v_3(d+1)>1\), \(v_3(r)=1\), so \(v_3(T)=3-2e<0\) is odd and \(\kappa\) is a unit. Taking \(q=9^hz\) with \(z=1\), the leading term after division by \(9^{2h}\cdot3^{3-2e}\) is the nonzero \(T_*z(z+1)\) modulo three. This already has the forbidden odd valuation.

It remains to take \(d\equiv2\pmod3\) and \(e=1\). Then \(T\equiv\kappa\equiv1\), \(\rho\equiv0\), and \(a_i\equiv1\) modulo three. The middle coefficient of (2) at \(q=0\) is exactly
\[
 T(0)-\rho(0)-\kappa(0)=1-R/100-C/9=-r^2/(d+2)^2-R/100.
\]
It has valuation \(t=v_3(r)\ge1\) because \(R/r\) is a unit and \(d+2\) is a unit. Its variation from \(q=0\) is divisible by \(q\) at three. If \(t<l-h\), use \(q=3^{2l-t}z\) and divide by \(3^{2(h+l)}\). The result is \(Az-1\) modulo three, where \(A\ne0\) is the unit part of the middle coefficient. If \(t>l-h\), use \(q=3^{h+l}z\) and divide by the same factor. The result is \(z^2-1\). Both have simple roots. At equality the latter substitution gives \(z^2+Az-1\), which has no root over \(\mathbb F_3\). We now assume precisely
\[
 d\equiv2\pmod3,\qquad v_3(d+1)=1,\qquad n_2-n_1=t=v_3(r).
\tag{3}
\]

## Binary path and maximum matching tests

Let \(g_j(x)\) be the matching polynomial of an unweighted path on \(j\) vertices. Then \(g_0=g_1=1\), \(g_j=g_{j-1}+xg_{j-2}\). In characteristic two \(g_{2k+1}=g_k^2\) by splitting at the central vertex. For a list of lengths \(j_i\ge2\), the product of the \(g_{j_i-1}\) is a square in \(\mathbb F_2[x]\) exactly when every odd length appears an even number of times. To see necessity use
\[
 g_{j-1}\bigl(x/(1+x)^2\bigr)=\frac{1+x^j}{(1+x)^j},
\]
obtained from the recurrence. If the product is a square, then so is \((1+x)^{\sum_i j_i}\prod_i(1+x^{j_i})\) in \(\mathbb F_2(x)\), hence in the polynomial ring by unique factorization. Its linear coefficient forces \(\sum_i j_i\) even. Delete pairs of identical factors and even-length factors, which are squares. The smallest remaining length, if any, gives an odd coefficient index with coefficient one, a contradiction. Sufficiency follows by pairing and the odd-path identity.

If both longer arms are even, the maximum matching uses a direct edge, and their perfect matchings are unique. This gives \(M_m\sim 2r(d^2+1)\). If one is odd of length \(2u+1\) and the other even of length \(2v\), the maximum matching may instead use the center edge of the odd arm. The free odd arm has \(u+1\) maximum matchings, one omitting the terminal edge and \(u\) including it. The odd arm entered from the center has a perfect matching of the remaining \(2u\) vertices. Therefore
\[
 M_m=L I^{u+v-2}\bigl[R(9+10u)+CL\bigr].
\tag{4}
\]

## Odd center degree

If \(d\equiv3\pmod4\), multiply the scale by \((d+1)(d+2)/2\). The resulting weights are integral and only the direct leaf edges have odd squared weights. Their number \(r\) is odd. This contradicts (1) modulo two.

For \(d\equiv1\pmod4\), the weights at scale \(6\) are integral at two and the only odd edges are the direct leaves and the internal edges. Since \(r\) is odd, the binary matching polynomial is \((1+x)g_{n_1-1}g_{n_2-1}\). The factor \(1+x=g_2\) is an extra length three. The criterion above forces one of \(n_1,n_2\) to be three and the other even. Then (4) has square class \(L(19R+CL)\) of valuation one at two. So \(m\) must be odd. But \(L(19R+CL)/2\equiv5\pmod8\), since \(C\equiv2\pmod4\), and the pair \((r,R/r)\) modulo eight is \((7,1)\) or \((3,5)\) according as \(d\equiv1\) or \(5\pmod8\). This excludes odd \(m\) too.

## Even center degree

If \(d\equiv0\pmod4\), the only odd edges are internal. The distinct lengths must both be even by the binary path criterion. Hence \(2r(d^2+1)\) must be a square or twice a square. Since \(d^2+1\) is odd and \(\gcd(r,d^2+1)\mid5\), every prime except possibly five has even valuation in \(d^2+1\). It follows that \(d^2+1\) is square or five times a square. The first option lies strictly between consecutive squares, and the second is impossible modulo eight since \(d^2+1\equiv1\).

If \(d\equiv2\pmod8\), multiply the original scale by \((d+1)(d+2)/4\), which is odd. The squared weights then reduce modulo four to zero on direct edges, one on the center and internal edges and two on terminal edges. The odd edges form a path on \(n_1+n_2-1\) vertices. The first coefficient rules out opposite parities of \(n_1,n_2\). In equal parity write \(n_1+n_2-1=2k+1\), so \(k\ge2\). Splitting this path gives \(g_{2k+1}=g_k^2+2xg_{k-1}g_k\) over the integers. Each terminal edge contributes \(2(2k-1)\) to the second coefficient, so the two together contribute zero modulo four. Thus \(M\equiv g_k^2\pmod2\) but
\[
 [x^2](M-g_k^2)\equiv2[x](g_{k-1}g_k)\equiv2\pmod4.
\]
Indeed the linear coefficient is one for \(k=2\) and \(2k-3\) otherwise. This contradicts (1), because \(U\equiv g_k\bmod2\) gives \(U^2\equiv g_k^2\bmod4\) and the second coefficient of \(2xV^2\) is divisible by four.

## The remaining degrees \(d\equiv6\pmod8\)

Let \(v=(d+1)/3\), which is odd, not divisible by three, and congruent to five modulo eight. If \(t\ge2\), then \(v=1+r/3\equiv1\pmod3\). Quadratic reciprocity gives
\[
 \left(\frac{-6}{v}\right)=\left(\frac{2}{v}\right)\left(\frac{v}{3}\right)=-1.
\]
Consequently some prime \(p>3\) dividing \(d+1\) has \(-6\) nonsquare modulo \(p\). For such a prime \(R\) has negative even valuation while \(C,I,L\) are integral at \(p\). In the weighted matching expression \(M(-1/Y)\), setting \(Y=Rz\) reduces it to \(1-1/z\) at units modulo \(p\). Its simple root at one lifts by Hensel's lemma. The unit part of \(2R\) has square class \(2r\equiv-6\pmod p\) since \(d\equiv-1\). The lifted root violates (1). This leaves only \(t=1\).

Then \(n_2=n_1+1\). Write \(s=v_2(d+2)\ge3\). We have \(v_2(R)=3\), \(v_2(C)=4-2s\), \(v_2(L)=1\), so (4) has valuation \(6-2s\), which is even. Thus \(m\) must be even. This forces \(n_1=2u+1\), \(n_2=2u+2\). If \(s=3\), the unit part of the maximum matching weight is congruent to \((d^2+4)/8\equiv5\pmod8\): the leading term is \(CL^2 I^{u+v'-2}\), with \(v'=n_2/2\), and the relative correction from \(R\) has valuation at least four. This excludes \(s=3\).

For \(s\ge4\), use \(v_3(R)=1\), \(v_3(C)=2\). If \(3\nmid u\), the bracket in (4) has valuation one at three, impossible. Hence \(n_1=6w+1\) for a positive integer \(w\). Change the scale to \(D=3(d+1)(d+2)/2\) and use \(R,C,I,L\) now for the new squared weights. They satisfy
\[
 I=\frac{9(d+1)^2(d+2)^2}{16}\equiv0\pmod8,\quad
 C=\frac{9(d+1)^2(d^2+4)}8\equiv1\pmod8,\quad R\equiv0\pmod8.
\]
The ratio \(L/I=10/9\) is unchanged. At \(Y=5I\), let \(f_j\) denote the matching polynomial of the last \(j\) vertices on a longer arm evaluated at \(-1/Y\). Then over the integers localized at two,
\[
 f_0=f_1=1,\qquad f_2\equiv7,\qquad f_j\equiv f_{j-1}-5f_{j-2}\pmod8\quad(j\ge3).
\]
From \(j=1\) onward the residues repeat \(1,7,2,7,5,2\), as is confirmed by computing the next pair. Therefore
\[
 \begin{split}
 I M(-1/Y)&=(I-R/5)f_{n_1}f_{n_2}
 -\frac C5(f_{n_1-1}f_{n_2}+f_{n_1}f_{n_2-1})\\
 &\equiv -5(2\cdot7+1)\equiv5\pmod8 .
 \end{split}
\]
But \(I\) is a square and \(2/Y\) has square class \(10\). A unit of the form \(a^2-10b^2\) over \(\mathbb Q_2\) has \(a\) a unit and \(b\) integral, since the two terms have opposite valuation parity. Its residue is one or seven modulo eight. This final contradiction completes the proof.

The original question is [Task 3](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-369710/mathdb-369710-solution.tex#L201-L202). The weights are from [Movahedi, p. 2](https://arxiv.org/pdf/2508.06531v1#page=2). The [forest norm theorem](https://github.com/ElonSG/trureturing/blob/cdf1803a1928743d3b8cae4f5ca588b5e4d05f0b/docs/research/dso-trees/spider-norm/SpiderProof.md) supplies (1).

## Independent checks and formal scope

TwoLong.lean formalizes the quadratic-reciprocity step that produces a prime divisor, the period-six recurrence and exceptional evaluation, and the final binary unit obstruction. The determinant expansion, local lifting, matching counts and reductions are proved above. OneLong.lean contains the modular second-coefficient fact used in the middle congruence class.

CheckTwoLong.rs constructs spiders from adjacency lists, obtains the weights from endpoint degrees and computes the matching sums through a rooted recursion. It validates the exact degree, first and applicable highest coefficients on 108 inputs, and the binary first- or second-coefficient obstruction on 704 additional inputs. An independent evaluation using the same graphs checks the final unit value on three inputs of lengths seven and eight. CheckCritical.rs verifies the ternary normalizations on 1,443 inputs, and CheckPrimes.rs checks the Jacobi symbol for 1,389 center degrees. The finite checks are independent of the general written argument.

    rustc --edition=2021 -D warnings -O -C overflow-checks=yes CheckTwoLong.rs -o checktwolong
    ./checktwolong
    rustc --edition=2021 -D warnings -O -C overflow-checks=yes CheckCritical.rs -o checkcritical
    ./checkcritical
    rustc --edition=2021 -D warnings -O -C overflow-checks=yes CheckPrimes.rs -o checkprimes
    ./checkprimes
    lean +leanprover/lean4:v4.35.0 -t0 -DwarningAsError=true -o TwoLong.olean TwoLong.lean
    leanchecker +leanprover/lean4:v4.35.0 TwoLong
