# Further center degrees for spiders with no direct leaves

Let a tree have a single center of degree $d\ge3$ and $d$ arms of lengths at least two, measured in edges. Repeated lengths are allowed. Use the diminished Sombor matrix with weights $\sqrt{a^2+b^2}/(a+b)$ on an edge joining degrees $a,b$.

**Theorem.** The energy is irrational in each of the following cases.

- $d\equiv4\pmod6$.
- $9\mid d+2$.
- $d$ is odd and $3\nmid d+2$.
- Some prime $p\ge7$ with $p\equiv3\pmod4$ divides $d+2$.

The first case includes all three classes $4,10,16$ modulo 18. The argument for the third class differs from the one for the first two.

## Polynomial criterion

At scale $D/\sqrt2$, write $M_k$ for the sum of products of squared edge weights over size-$k$ matchings. Let $m$ be the maximum matching size, $W(z)=\sum_k M_k z^k$ and $P(Y)=Y^m W(-1/Y)$. The determinant expansion of the scaled matrix has the form $X^{|V|-2m}P(X^2)$ because a forest has no permutation cycles of length greater than two supported on edges. Assume that the squared edge weights are integral. The forest norm result implies that rational energy requires
$$P(Y)=Y^{m\bmod2}A(Y)^2-2Y^{(m+1)\bmod2}B(Y)^2$$
with $A,B\in\mathbb Z[Y]$.

In a field of odd characteristic, suppose $y\ne0$ and $2y$ is not a square. At a zero $y$ of the reduced polynomial, both $A(y)$ and $B(y)$ must vanish. For even $m$, this follows from $A(y)^2=2yB(y)^2$. For odd $m$, one has $(yA(y))^2=2yB(y)^2$. Removing $(Y-y)^2$ preserves the form, so the multiplicity at $y$ is even. A power of $Y$ multiplying the polynomial does not change that multiplicity.

## Modulo three

When $3\mid d+2$, put $t=(d+2)/3$ and take $D=2(d+2)$. The squared weights of a center edge, a leaf edge and an internal edge are
$$C=2(d^2+4),\qquad L=10t^2,\qquad I=9t^2.$$
Thus $C\equiv1$ and $I\equiv0$ modulo three. When $3\mid t$, also $L\equiv0$. The only surviving edges form the center star, giving $W(z)\equiv1+dz\equiv1+z$. Hence $P(Y)\equiv Y^{m-1}(Y-1)$, a simple root at one. This proves the second case at any parity of $d$.

When $3\nmid t$, one has $L\equiv1$. Write $j$ for the number of arms of length exactly two. Avoiding the center permits all subsets of the $d$ leaf edges. Each center edge of a longer arm permits all of them as well, while a center edge of a length-two arm excludes just its own leaf edge. Thus
$$
\begin{aligned}
W(z)&\equiv(1+z)^d+(d-j)z(1+z)^d+jz(1+z)^{d-1}\\
&=(1+z)^{d-1}(1+(d+1)z+(d-j)z^2).
\end{aligned}
$$
Clearing powers of $Y$ and using $d\equiv1\pmod3$ gives
$$Y^{\max(d+1-m,0)}P(Y)
\equiv Y^{\max(m-d-1,0)}(Y-1)^{d-1}\big((Y-1)^2-j\big).$$
The multiplicity at one is $d+1$ when $j\equiv0\pmod3$, and $d-1$ otherwise. For even $d$ both are odd, contradicting the norm criterion since two is not a square modulo three. Together with the preceding case this proves the first assertion.

When $3\nmid d+2$, take $D=6(d+2)$. The weights are $C=18(d^2+4)$, $L=10(d+2)^2$ and $I=9(d+2)^2$. Modulo three only the $d$ disjoint leaf edges survive, each of weight one. Therefore $P(Y)\equiv Y^{m-d}(Y-1)^d$. Odd $d$ gives the claimed contradiction.

For the two-edge-arm count $j\equiv2\pmod3$ in the case $3\mid d+2$, $9\nmid d+2$, there is also a written argument independent of parity. The factor $(Y-1)^2-2$ is irreducible over $\mathbb F_3$. Its root $y$ in $\mathbb F_9$ has norm $-1$ and so does $2y$. A square has square norm, so $2y$ is not a square. This root occurs with multiplicity one. This additional observation is separate from the Lean statements below.

## Other odd primes

Let $p\ge7$ be a prime divisor of $d+2$ with $p\equiv3\pmod4$. Again take $D=6(d+2)$. Modulo $p$, the squared weights reduce to $C\equiv144$, $L\equiv I\equiv0$. Thus
$$P(Y)\equiv Y^{m-1}(Y+288).$$
The simple root $y=-288$ is nonzero, and $2y=-24^2$ is not a square because $-1$ is a nonsquare modulo $p$. This proves the fourth assertion.

## Verification

CenterDegree.lean uses the forest norm theorem in SpiderNorm. Theorem CenterDegree.irrational assumes an acyclic graph on a finite vertex set, the Hermitian matrix condition, an integral squared weight for one edge at the indicated scale, and a monic integral $P$ with nonzero constant term satisfying the characteristic identity. Its remaining hypothesis is one of the three polynomial reductions above. CenterDegree.all_long handles the two surviving weight types modulo three for even $d$, CenterDegree.star_or_leaves handles an odd power of $Y-1$, and CenterDegree.prime_star handles the prime divisor condition via Mathlib's ZMod.exists_sq_eq_neg_one_iff. The matching expansions and their specialization to the graph are written proofs.

With the earlier dependencies available on the Lean path, run

    lean +leanprover/lean4:v4.35.0 --trust=0 -j2 -DwarningAsError=true -o CenterDegree.olean CenterDegree.lean
    leanchecker +leanprover/lean4:v4.35.0 CenterDegree

The independent checker constructs a tree for every $3\le d\le38$ and $0\le j\le d$. The other arms have lengths three through six cyclically. It computes degrees and matching polynomials by a rooted recursion. Its output counts reductions, not distinct trees, since a prime test may be repeated on a tree checked modulo three.

    rustc --edition 2021 -D warnings -C overflow-checks=yes VerifyCenters.rs -o check
    ./check

Observed output

    star, both, leaves, prime star = [86, 172, 516, 270]

The original question is [Task 3, lines 201–202](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-369710/mathdb-369710-solution.tex#L201-L202). The definition is from [Movahedi, p. 2](https://arxiv.org/pdf/2508.06531v1#page=2). The unrestricted assertion for trees remains open.

The [forest norm theorem](https://github.com/ElonSG/trureturing/blob/cdf1803a1928743d3b8cae4f5ca588b5e4d05f0b/docs/research/dso-trees/spider-norm/SpiderProof.md#L9-L26) and the [four-arm theorem](https://github.com/ElonSG/trureturing/blob/cdf1803a1928743d3b8cae4f5ca588b5e4d05f0b/docs/research/dso-trees/four-arms/FourArms.md) are the preceding results. Codex research agents developed and independently verified these extensions. Original additions in this directory are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
