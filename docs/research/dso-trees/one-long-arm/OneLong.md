# A spider with exactly one longer arm

A spider with \(d-1\) direct leaves at its center and one arm of length \(n\ge2\) has irrational diminished Sombor energy for every \(d\ge3\). All lengths count edges from the center.

## Matching polynomial and the necessary identity

Let \(A\) be the diminished Sombor matrix, with entries \(\sqrt{a^2+b^2}/(a+b)\) on an edge of endpoint degrees \(a,b\). At scale \(6A/\sqrt2\) the rational squared edge weights are
\[
 R=\frac{18(d-1)(d^2+1)}{(d+1)^2},\qquad
 C=\frac{18(d^2+4)}{(d+2)^2},\qquad I=9,\qquad L=10.
\]
Here \(R\) is the sum of the direct leaf weights, \(C\) is the first edge of the longer arm, \(I\) is an internal weight and \(L\) is the terminal weight. Since no matching selects two direct leaf edges, their total contribution is identical to one edge of squared weight \(R\).

Let \(M(t)=\sum_{j=0}^m M_jt^j\) be the weighted matching polynomial, where \(M_j\) is the sum of products of squared weights over \(j\)-edge matchings. Nonzero terms in the characteristic determinant use only fixed points and transpositions because the graph has no cycles. Thus the characteristic polynomial is \(X^N M(-X^{-2})\), where \(N\) is the vertex count. The companion forest norm theorem says that rational energy requires the reduced polynomial \(P(Y)=Y^mM(-1/Y)\) at an integral scale to equal \(Y^{m\bmod2}G(Y)^2-2Y^{(m+1)\bmod2}H(Y)^2\) for integral \(G,H\). Reversing the coefficients with \(Y=-1/t\) gives
\[
 M(t)=U(t)^2+2tV(t)^2,\qquad M_m\sim 2^{m\bmod2}.
\tag{1}
\]
The symbol \(\sim\) means equality of rational square classes. These identities also hold at scale \(6\) with \(U,V\in\mathbb Q[t]\): rescaling from \(D\) to \(6\) replaces \(t\) by \(t/(D/6)^2\) and divides \(V\) by \(D/6\). Whenever \(R,C,I,L\) come from individual squared weights integral at two, the denominators of \(U,V\) can all be chosen odd, by clearing just the odd parts of the degree sums. We choose \(U(0)=1\). Both summands have nonnegative leading coefficient and opposite degree parity, so \(2\deg U\le m\) and \(1+2\deg V\le m\) when they are nonzero.

The matching number is \(m=1+\lfloor n/2\rfloor\), attained by selecting a direct leaf edge and a maximum matching on the long arm. If \(n=2u\), the arm's perfect matching is unique and a maximum matching of the spider must use a direct edge. If \(n=2u+1\), a maximum matching may also enter the long arm from the center. The \(u+1\) maximum matchings on the free odd arm leave an odd-indexed vertex unmatched. One omits the terminal edge and the other \(u\) include it. This gives the exact formulas
\[
 M_m=\begin{cases}
 R L I^{u-1},&n=2u,\\
 I^{u-1}\{R(I+uL)+CL\},&n=2u+1.
 \end{cases}
\tag{2}
\]
In particular the even case has square class \(5(d-1)(d^2+1)\).

## Local tests

Set \(F(Y)=M(-1/Y)\) and let \(f_j(Y)\) be the matching polynomial at \(-1/Y\) of the last \(j\) vertices of the arm. Then \(f_0=f_1=1\), \(f_2=1-L/Y\), \(f_j=f_{j-1}-(I/Y)f_{j-2}\) for \(j\ge3\), and
\[
 F(Y)=(1-R/Y)f_n(Y)-(C/Y)f_{n-1}(Y).
\tag{3}
\]
A simple nonzero root \(Y\) of \(F\) in a local field is impossible if \(2Y\) is nonsquare there. Indeed (1) forces both \(U(-1/Y)\) and \(V(-1/Y)\) to vanish at such a root, and differentiation then gives \(F'(Y)=0\).

If \(d\equiv0\pmod3\), the only nonzero squared weight modulo three is \(L\equiv1\). Thus (3) gives \(F(Y)\equiv1-1/Y\). Its simple root at one lifts by Hensel's lemma, and \(2Y\) is a nonsquare unit. Henceforth assume \(3\nmid d\).

We will use the following consequence of the same root test at primes \(p>3\). If \(p\mid d+2\), then \(C\) has negative valuation while \(R,I,L\) are integral at \(p\); with \(Y=Cz\), the reduction of \(F(Cz)\) at units is \(1-1/z\). After dividing \(C\) by its even power of \(p\), its unit part is a square modulo \(p\), since \(d^2+4\equiv8\pmod p\). Its simple lifted root gives a contradiction if \(2\) is nonsquare modulo \(p\). If \(p\mid d+1\), the same argument at \(Y=Rz\) works when \(-1\) is nonsquare modulo \(p\), since \(2\) times the unit part of \(R\) has square class \(2(d-1)\equiv-4\). The necessary primes below exist by the multiplicativity of the quadratic characters of \(2\) modulo eight and \(-1\) modulo four on odd numbers.

For the binary coefficient test, suppose the odd squared edges form a unit path on \(2k+1\) vertices, \(k\ge2\), and every edge in that path has squared weight one modulo four. Suppose each remaining edge has weight zero modulo four except for two edges of weight two modulo four at the opposite ends of the path. This includes a single edge of weight \(R\) representing the direct leaf star. Let \(g_j(t)\) be the integer matching polynomial of the unit path on \(j\) vertices. Splitting at the middle gives \(g_{2k+1}=g_k^2+2tg_{k-1}g_k\). The two terminal edges each have \(2k-1\) compatible path edges. They give total zero modulo four to the second coefficient. Hence \(M\equiv g_k^2\pmod2\) and
\[
 [t^2](M-g_k^2)\equiv 2[t](g_{k-1}g_k)\equiv2\pmod4.
\tag{4}
\]
The last linear coefficient is \(1\) for \(k=2\) and \(2k-3\) otherwise. In (1), \(U\equiv g_k\pmod2\) implies \(U^2\equiv g_k^2\pmod4\), and the second coefficient of \(2tV^2\) is a multiple of four. This contradicts (4).

## Exhaustive classification

| Center degree, given \(3\nmid d\) | Even \(n\) | Odd \(n\) |
|---|---|---|
| \(d\equiv0\pmod4\) | Maximum matching modulo eight | First matching coefficient modulo two |
| \(d\equiv6\pmod8\) | Simple root at \(Y/C\equiv1\pmod2\) | Same |
| \(d\equiv2\pmod8\) | First matching coefficient modulo two | Second coefficient for \(n\ge5\), and the tests below for \(n=3\) |
| \(d\equiv1\pmod4\) | Second coefficient for \(n\ge6\), and the tests below for \(n=2,4\) | First matching coefficient modulo two |
| \(d\equiv7,11,15\pmod{16}\) | Simple root at \(Y/R\equiv1\pmod2\) | Same |
| \(d\equiv3\pmod{16}\) | Coprimality and the maximum coefficient | Maximum coefficient at two and three, or a prime divisor of \(d+2\) |

The checks in the table are as follows.

### Even \(d\)

If \(d\equiv0\pmod4\), the even-length square class \(5(d-1)(d^2+1)\) is odd and congruent to \(3\) or \(7\) modulo eight. It is neither square nor twice square. For odd \(n\), \(R,C,L\) are even and the \(n-2\) internal edges of weight \(I\) give an odd \(M_1\), which (1) forbids.

If \(d\equiv6\pmod8\), put \(s=v_2(d+2)\ge3\). Then \(v_2(C)=4-2s\le-2\) is even, and \(R,I,L\) are integral at two. For \(Y=Cz\), equation (3) reduces to \(1-1/z\) at units, so it has a simple root with \(z\equiv1\pmod2\). The valuation of \(2Y\) is odd, giving the contradiction.

If \(d\equiv2\pmod8\), then \(R,L\equiv2\pmod4\) and \(C,I\equiv1\pmod4\). There are \(n-1\) odd edges, so even \(n\) gives an odd \(M_1\). For odd \(n\ge5\), the center and the internal edges form the path in (4).

For \(n=3\), \(m=2\) and \(M_2=19R+10C\). Put \(a=(d+1)^2\), \(b=((d+2)/4)^2\), \(c=9(d^2+4)/8\), and \(r_0=18(d-1)(d^2+1)\). The product \(ab\) is an odd square and \(abM_2=19r_0b+10ca\). Direct reduction gives
\[
\begin{array}{c|rrrr}
 d\bmod32&2&10&18&26\\\hline
 abM_2\bmod64&24&16&24&48 .
\end{array}
\]
The 24 and 48 residues are nonsquares. If \(d\equiv10\pmod{32}\) and \(d\equiv1\pmod3\), then \(d+1\equiv3\pmod4\) and is not divisible by three. It has a prime divisor \(p>3\) congruent to three modulo four. If \(d\equiv2\pmod3\) instead, then \((d+2)/4\equiv3\pmod8\) and is not divisible by three, so it has a prime divisor \(p>3\) for which \(2\) is nonsquare. Both possibilities are excluded by the root tests above.

### Odd \(d\equiv1\pmod4\)

Now \(R\equiv0\pmod4\), \(C,L\equiv2\pmod4\), and \(I=9\). Consequently \(M_1\) is odd for odd \(n\). If \(n\) is even and at least six, the internal edges on \(n-1\) vertices give the path in (4). For \(n=2,4\) we use the following additional checks.

- If \(n=2\) and \(d\equiv5\pmod8\), \(v_2(M_2)=3\) by (2), impossible since \(m=2\).
- If \(n=2\) and \(d\equiv1\pmod8\), \(M_1=R+C+L\equiv4\pmod8\) and \(M_2=RL\equiv0\pmod{16}\). For \(m=2\), (1) gives \(M_1=2a_1+2b_0^2\), \(M_2=a_1^2\) with \(a_1,b_0\) integral at two. Hence \(a_1\equiv0\pmod4\), while \(b_0^2\equiv2\pmod4\), impossible.
- If \(n=4\) and \(d\equiv5\pmod8\), \(m=3\) and the square-class requirement reduces to \(5xy\) square for the coprime odd integers \(x=(d-1)/4\), \(y=(d^2+1)/2\). Indeed any common prime divides both \(d-1\) and \(d^2+1\), hence divides two. Now \(y\equiv5\pmod8\), so \(y\) is not square and \(5xy\) square forces \(y=5z^2\). This is impossible modulo three since \(d^2+1\equiv2\) but \(10z^2\) is zero or one.
- If \(n=4\) and \(d\equiv1\pmod8\), write \(U=1+a_1t\), \(V=b_0+b_1t\), as (1) permits for \(m=3\). Here \(M_3=90R=2b_1^2\), so \(v_2(R)\) must be even. Since \(v_2(R)=v_2(d-1)\ge3\), this implies \(v_2(R)\ge4\) and \(b_1\equiv0\pmod4\). But \(C\equiv10\pmod{16}\) and \(M_2=28R+90+19C\equiv8\pmod{16}\), which is incompatible with \(a_1^2+4b_0b_1\).

### Odd \(d\equiv3\pmod4\)

Put \(s=v_2(d+1)\ge2\). Then \(v_2(R)=3-2s\), while \(v_2(C)=v_2(L)=1\), \(v_2(I)=0\). The equation \(F(Rz)=0\) becomes
\[
 z=1+(C/R)f_{n-1}(Rz)/f_n(Rz).
\]
All \(f_j(Rz)\) are units for odd \(z\). Thus this equation has a simple root \(z\equiv1\pmod2\) by Hensel's lemma. Its residue is \(1\pmod8\) for \(s\ge3\), and \(5\pmod8\) for \(s=2\), since \(C/R\) has valuation \(2s-2\). The unit part of \(2R\) is
\[
 9\frac{(d^2+1)}{2}\frac{(d-1)}{2}
    \left(\frac{d+1}{2^s}\right)^{-2}
 \equiv5(d-1)/2\pmod8
 \quad\text{if }d\equiv3,5\pmod8,
\]
and it is \((d-1)/2\) modulo eight if \(d\equiv1,7\pmod8\). In particular for \(s\ge3\) the unit part of \(2Rz\) is \(3\) or \(7\), and for \(s=2\) it is \((d-1)/2\pmod8\). This gives a nonsquare except when \(d\equiv3\pmod{16}\).

Assume \(d\equiv3\pmod{16}\). For even \(n\) the maximum weight has even valuation at two. Thus it must be square, and (2) gives \(5xy\) square for the coprime odd integers \(x=(d-1)/2\), \(y=(d^2+1)/2\). Again \(y\equiv5\pmod8\) forces \(y=5z^2\), impossible modulo three. For odd \(n=2u+1\), equation (2) has square class \(R(9+10u)+CL\) of valuation \(-1\) at two, so \(m\) must be odd. If \(d\equiv1\pmod3\), then \(v_3(R)\ge2\) and \(v_3(C)=2-2v_3(d+2)\le0\). The leading unit of \(CL\) after removing that even power of three is one modulo three, because \(2(d^2+4)\equiv1\), \(L\equiv1\), and the denominator's remaining unit is a square. Hence \(R(9+10u)+CL\) is a square at three, whereas \(2\) is not. If \(d\equiv2\pmod3\), then \(d+2\equiv5\pmod8\) and \(3\nmid d+2\), so it has a prime divisor \(p>3\) at which \(2\) is nonsquare. The earlier root test applies.

This proves the result for every \(d\ge3\) and \(n\ge2\).

The original question is [Task 3](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-369710/mathdb-369710-solution.tex#L201-L202). The weights are from [Movahedi, p. 2](https://arxiv.org/pdf/2508.06531v1#page=2). The [forest norm theorem](https://github.com/ElonSG/trureturing/blob/cdf1803a1928743d3b8cae4f5ca588b5e4d05f0b/docs/research/dso-trees/spider-norm/SpiderProof.md) supplies the necessary condition (1).

## Independent checks and formal scope

OneLong.lean verifies the second-coefficient congruence, the two low-degree coefficient contradictions, and the three nonsquare entries in the modulo-64 table. The three-vertex lemma uses \(d=2+8k\). The graph model and local root arguments are proved in the text above.

CheckGraph.rs constructs each tree from its adjacency lists, obtains degrees from the graph, and computes its weighted matching polynomial using a rooted recursion. It checks the maximum and first coefficients for all 224 choices of \(3\le d\le30\) and \(2\le n\le9\). It also checks the discrepancy (4) on 23 inputs and the short-arm coefficient residues on seven inputs. The finite enumeration checks the formulas independently of their derivation.

    rustc --edition=2021 -D warnings -O -C overflow-checks=yes CheckGraph.rs -o checkgraph
    ./checkgraph
    lean +leanprover/lean4:v4.35.0 --trust=0 -DwarningAsError=true -o OneLong.olean OneLong.lean
    leanchecker +leanprover/lean4:v4.35.0 OneLong

For at least three long arms use the [mixed-arm theorem](https://github.com/ElonSG/trureturing/blob/8f637a2fe96b48637662782df94448a9a04b3dd9/docs/research/dso-trees/three-long-arms/MixedLift.md) and [the case without direct leaves](https://github.com/ElonSG/trureturing/blob/8f637a2fe96b48637662782df94448a9a04b3dd9/docs/research/dso-trees/all-long-arms/Lift.md). Two longer arms of equal length are covered by the [twin-path theorem](https://github.com/ElonSG/trureturing/blob/8f637a2fe96b48637662782df94448a9a04b3dd9/docs/research/dso-trees/TwinArms.lean#L174-L191). The remaining spider case has precisely two longer arms of distinct lengths. Codex research agents developed and independently checked the written proof and certificate. Original additions are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
