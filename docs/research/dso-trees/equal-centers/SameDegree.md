# Two equal-degree centers joined by an arbitrary path

Let \(d\ge3\). Join two vertices of degree \(d\) by a path of length \(L\ge1\) and attach \(d-1\) direct leaves to each center. Every internal vertex of the joining path has degree two. The diminished Sombor energy is irrational for every \(d,L\).

## Spectral reduction and necessary conditions

Use the scaled matrix \(B=6A/\sqrt2\) where the edge weights of \(A\) are \(\sqrt{a^2+b^2}/(a+b)\) at endpoint degrees \(a,b\). Put
\[
 U=\frac{(d-1)(d^2+1)}{(d+1)^2},\qquad V=\frac{d^2+4}{(d+2)^2},
 \qquad R=18U,\quad C=18V,\quad I=9.
\]
The sum-zero vectors on each leaf set contribute only zero eigenvalues. Replace each leaf set by its normalized constant vector. The nonzero spectrum then comes from a path on \(L+3\) vertices. For \(L\ge2\) its successive squared edge weights are \(R,C,I,\ldots,I,C,R\), with \(L-2\) occurrences of \(I\). For \(L=1\) the three squared weights are \(R,9,R\).

Suppose the original energy is rational. Every automorphism of the algebraic numbers over \(\mathbb Q\) sends entries of \(A\) to themselves up to signs. The signs are absorbed by diagonal conjugation, assigning vertex signs successively on the tree. Thus the automorphism permutes the spectrum with multiplicity. It cannot send a positive eigenvalue to a negative one, because the sum of the positive eigenvalues is the rational half-energy and the original positive multiset has the largest possible sum among submultisets of that size. The same argument applies to negative eigenvalues by negation.

Consider any zero-diagonal symmetric path block of the scaled spectrum with rational squared edge weights. Write \(P(Y)\) for the product of \(Y-s^2\) over its positive eigenvalues \(s\), and \(m=\deg P\). Its nonzero roots occur in opposite pairs, so the squared positive roots form an invariant multiset by the rational characteristic polynomial. After an integral scaling, the scaled positive values are algebraic integers. By the sign argument their elementary symmetric sums are rational for even indices and rational multiples of \(\sqrt2\) for odd indices, because the scaling \(D/\sqrt2\) changes sign exactly when \(\sqrt2\) changes sign. The even-index sums are integers. For an odd-index sum \(x\), the rational algebraic integers \(x^2,\sqrt2x\) are integers, and the square of \(\sqrt2x\) is even, so \(x\in\sqrt2\mathbb Z\). Multiplying the two signed products over the positive eigenvalues gives
\[
 P(Y)=Y^{m\bmod2}G(Y)^2-2Y^{(m+1)\bmod2}H(Y)^2.
\]
Reversing coefficients in the weighted matching polynomial \(M(t)=(-t)^mP(-1/t)\) gives \(M=A_0^2+2tB_0^2\). At the original rational scale the coefficients of \(A_0,B_0\) are rational, and they are integral at two if the squared weights are integral at two. In the latter case one can choose an odd scale multiplier to clear the remaining denominators. In all cases the maximum matching coefficient must have square class \(2^{m\bmod2}\). These facts apply to each zero-diagonal block individually, since rationality of the characteristic polynomial provides the needed invariance of its roots.

## Adjacent centers

For \(L=1\), let \(s_1,s_2>0\) be the two positive eigenvalues of the unscaled path block. Then \(s_1^2+s_2^2=2U+1/2\) and \(s_1s_2=U\), whence \((s_1+s_2)^2=4U+1/2\). This must be a rational square.

If \(d\) is even or \(d\equiv1\pmod4\), \(U\) is integral at two, and \(4U+1/2\) has valuation \(-1\). For \(d\equiv3\pmod4\), let \(s=v_2(d+1)\ge2\). Then \(v_2(U)=2-2s\). When \(s=2\), the same valuation \(-1\) results. For \(s=3\), the unit part of \(U\) is \((d-1)/2\equiv3\pmod8\), so the unit part of \(4U+1/2\) is \(3+2=5\pmod8\). For \(s\ge4\) the unit part is \((d-1)/2\equiv7\pmod8\). None is square.

## Even joining length

Let \(L=2k\), \(k\ge1\). Reflection about the middle vertex splits the path into two zero-diagonal blocks, of sizes \(k+1\) and \(k+2\). The antisymmetric block omits the middle vertex and has squared edge list \(R,C,I,\ldots,I\) for \(k\ge2\), with \(k-2\) copies of \(I\). For \(k=1\) it has just \(R\). The symmetric block adds a final edge to the middle vertex, with squared weight \(2I\) for \(k\ge2\) and \(2C\) for \(k=1\). The factor two comes from the normalized symmetric sum of the two vertices adjacent to the middle.

Exactly one block has even size. Its unique perfect matching has weight \(R I^{(k-1)/2}\) for odd \(k\) and \(2R I^{k/2}\) for even \(k\). Consequently \(U\) must be either square or twice square. If \(d\) is even, the odd integers \(d-1,d^2+1\) are coprime. Then \(U\) has even valuation at two, so it must be square, which would force \(d^2+1\) square. If \(d\equiv3\pmod4\), write \(s=v_2(d+1)\). Then \(v_2(U)=2-2s\) is even and its unit part is \((d-1)(d^2+1)/4\) modulo eight, as the odd denominator left after dividing out powers of two is a square. For \(d\equiv3,7,11,15\pmod{16}\) these units are respectively \(5,3,1,7\) modulo eight. For \(d\equiv11\pmod{16}\), use that the odd numerators \((d-1)/2\) and \((d^2+1)/2\) are coprime. The latter is five modulo eight, so their product cannot be square.

For \(d\equiv1\pmod4\), \(R\equiv0\pmod4\), \(C\equiv2\pmod4\), \(I\equiv1\pmod4\). If \(k\ge3\) is odd, the antisymmetric block has an odd first matching coefficient, namely \(R+C+(k-2)I\). If \(k\ge6\) is even, the symmetric block contains a path of \(k-1=2j+1\) vertices with unit weights modulo four, flanked by two edges of weight two modulo four. Let \(g_j\) denote the matching polynomial of a unit path on \(j\) vertices. Splitting at the middle gives \(g_{2j+1}=g_j^2+2tg_{j-1}g_j\). Each flanking edge has \(2j-1\) compatible unit edges, so together they contribute zero modulo four to the second coefficient. Thus \(M\equiv g_j^2\pmod2\) but
\[
 [t^2](M-g_j^2)\equiv2[t](g_{j-1}g_j)\equiv2\pmod4.
\]
The linear coefficient is one for \(j=2\) and \(2j-3\) otherwise. This contradicts \(A_0\equiv g_j\bmod2\), which implies \(A_0^2\equiv g_j^2\bmod4\), while \([t^2](2tB_0^2)\) is divisible by four. If \(k=4\), the antisymmetric block has rank parameter \(m=2\) and maximum matching coefficient \(2RI+CI\), of valuation one at two, which is impossible.

For \(k=1\), the two blocks require \(U\) and \(U+2V\) to be squares. Since \(v_2(U)\ge1\), the former forces \(v_2(U)\ge2\), making the latter have valuation one. For \(k=2\), the antisymmetric block requires \(U+V\) square, and the symmetric block requires \(2RI\) square, hence \(U\) square. Then \(M_1=18(U+V+1)\equiv4\pmod8\) because \(U+V\) is a square unit, and \(M_2=2RI\equiv0\pmod{16}\). But \(M_1=2a+2b^2,\ M_2=a^2\) by the rank-two identity, forcing \(4\mid a\) and \(b^2\equiv2\pmod4\).

## Odd joining length at least three

Let \(L=2k+1\), \(k\ge1\). For odd \(k\), the full path has even size and maximum matching coefficient \(R^2 I^k\), a square, while \(m=k+2\) is odd. This is impossible.

For even \(k\ge2\), use the symmetric half-block \(J\) of size \(k+2=2h\). Its squared edge list is \(R,C,I,\ldots,I\) with \(k-1\) copies of \(I\). Its only nonzero diagonal entry is \(3\) at the last vertex, coming from the edge across the reflection axis. The antisymmetric block has the opposite last diagonal. The characteristic polynomial \(F(X)=\det(XI-J)\) is rational. The last diagonal entry can be continuously varied from zero to three without changing the determinant, since the preceding zero-diagonal path has odd size and determinant zero. Therefore \(J\) has \(h\) positive and \(h\) negative eigenvalues, as at diagonal zero.

Let \(G(X)\) be the monic product over the positive roots of \(F(X)\). The preceding sign argument shows that every automorphism fixing \(\sqrt2\) preserves these roots and every automorphism changing its sign maps them to the negative roots of \(F\). Indeed \(F\) is rational and the unscaled eigenvalues cannot change sign. Hence \(G=A_1+\sqrt2 B_1\) with \(A_1,B_1\in\mathbb Q[X]\), and, denoting the conjugation changing the sign of \(\sqrt2\) by a bar,
\[
 F(X)=G(X)\overline{G}(X)
     =A_1(X)^2-2B_1(X)^2.
\]
The two factors are conjugates. Write \(v(A_1)\) and \(v(B_1)\) for their minimum coefficient valuations at two, with \(v(0)=+\infty\). The two displayed products have minimum valuations \(2v(A_1)\) and \(1+2v(B_1)\), as their reductions after normalization are nonzero squares in \(\mathbb F_2[X]\). These valuations are of opposite parity if both finite. Thus dividing \(F\) by the power of two corresponding to its minimum coefficient valuation must give a square modulo two.

This is impossible. If \(R,C\) are integral at two, \(F\) is monic, with coefficient \(-3\) at degree \(2h-1\). Otherwise exactly one of \(R,C\) has negative valuation, as \(R\) can be nonintegral only for \(d\equiv3\pmod4\) and \(C\) only for \(d\equiv6\pmod8\). In the determinant expansion separate matchings that use the edge of negative valuation. After dividing by its squared weight and reducing modulo two, only the terms using that edge survive, giving the monic characteristic polynomial of the submatrix obtained by deleting both endpoints of that edge. Its size is even, and it retains the last diagonal entry \(3\) since \(k\ge2\). Its next-to-leading coefficient is again odd. The reduction therefore has an odd exponent with nonzero coefficient and cannot be square.

## Verification

SameDegree.lean verifies the normalized polynomial obstruction, namely that a polynomial with an odd coefficient at an odd index cannot have either of the two forms obtained from \(A_1^2-2B_1^2\) by clearing odd denominators and the common power of two. The spectral reflection, field-conjugation argument and remaining arithmetic are proved above. The earlier OneLong.lean contains the low-degree and second-coefficient identities.

CheckSame.rs independently constructs the original graph, evaluates the characteristic determinant by a rooted matching recursion, and verifies the product of the two reflection blocks modulo the prime \(1000003\) on 1,872 inputs. It verifies the corresponding half-block constant coefficient on 936 even-length inputs and independently checks the two relevant leading coefficient valuations on 390 odd-length inputs.

    rustc --edition=2021 -D warnings -O -C overflow-checks=yes CheckSame.rs -o checksame
    ./checksame
    lean +leanprover/lean4:v4.35.0 -t0 -DwarningAsError=true -o SameDegree.olean SameDegree.lean
    leanchecker +leanprover/lean4:v4.35.0 SameDegree

The original question is [Task 3](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-369710/mathdb-369710-solution.tex#L201-L202), with definitions from [Movahedi, p. 2](https://arxiv.org/pdf/2508.06531v1#page=2). The sign argument is the previously established forest norm method.

This argument uses the [forest norm condition](../spider-norm/SpiderProof.md) and the [coefficient tests](../one-long-arm/OneLong.lean). Codex research agents developed and independently checked the proof. Original additions are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
