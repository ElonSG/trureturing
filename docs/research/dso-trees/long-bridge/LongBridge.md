# Binary obstructions for trees with two centers

Let \(d,e\ge3\) be the degrees of two vertices joined by a path of length \(L\ge3\). There are \(d-1\) direct leaves at the first center and \(e-1\) at the second, and all internal vertices of the joining path have degree two. For even \(L\ge8\) the diminished Sombor energy is irrational except possibly when the two degrees, in some order, are \(3\pmod4\) and \(0,1\pmod4\). For \(L=6\), the additional possible exception is two degrees six modulo eight with \(v_2(d+2)=v_2(e+2)\). For odd \(L\ge5\) it is irrational except possibly when \(L\equiv1\pmod4\) and the two degrees, in some order, are \(3\pmod{16}\) and \(2\pmod8\).

## Norm and normalization

At scale \(6A/\sqrt2\), for the diminished Sombor matrix \(A\), the weighted matching polynomial \(M(x)\) is that of the path whose squared edge weights are
\[
 R_d,\ C_d,\ \underbrace{I,\ldots,I}_{L-2},\ C_e,\ R_e,\qquad
 R_a=18(a-1)(a^2+1)/(a+1)^2,\quad C_a=18(a^2+4)/(a+2)^2,\quad I=9.
\]
In fact at each center a matching may use at most one direct leaf, so its choices sum to the single weight \(R_a\). The forest norm theorem gives
\[
 M(x)=U(x)^2+2xV(x)^2
\tag{1}
\]
for rational polynomials \(U,V\) whenever the energy is rational. To use that theorem at a rational scale, first choose an integral scale \(D\) and reverse the reduced norm identity with \(Y=-1/x\) and the multiplier \((-x)^m\), where \(m=\deg M\). The characteristic polynomial of the scaled tree is \(X^N M(-X^{-2})\) by expansion into disjoint transpositions and fixed points. Replacing \(x\) by \(x/(D/6)^2\) and dividing the second polynomial by \(D/6\) gives (1). The leading coefficient has square class \(2^{m\bmod2}\).

A polynomial with coefficients integral at two is called primitive here if at least one coefficient is a unit at two. The minimum coefficient valuation of a rational polynomial \(U\) is denoted \(v(U)\), with \(v(0)=+\infty\). Its square has minimum valuation \(2v(U)\) because the primitive reduction of \(U\) has nonzero square modulo two. Hence \(v(M)=\min(2v(U),1+2v(V))\); the two valuations cannot tie when finite. Let \(W\) be any nonzero rational number of valuation \(v(M)\), \(Q=M/W\), and let \(\epsilon=v(M)\bmod2\). Then (1) gives
\[
 Q\bmod2=x^\epsilon S(x)^2
\tag{2}
\]
for a nonzero \(S\in\mathbb F_2[x]\). Moreover the coefficients of \(Q\) whose indices have parity \(\epsilon\) agree modulo four with those of \(u x^\epsilon S_0^2\), where \(u\) is a unit at two and \(S_0\) is any integral lift of \(S\). To see this, divide (1) by the minimum power \(2^{v(M)}\). The term at the minimum is a square or \(x\) times a square, and the other term has a factor of two. The other term contributes zero modulo four at the indicated coefficient indices, as its square has even coefficients at odd indices before any shift by \(x\). A change in the choice of lift does not change the square modulo four. The odd unit \(u=2^{v(M)}/W\) accounts for the normalization.

The two weights at a center have these types.
\[
\begin{array}{c|cc}
a &R_a&C_a\\ \hline
a\equiv0\pmod4 &2\pmod4&2\pmod4\\
a\equiv1\pmod4 &0\pmod4&2\pmod4\\
a\equiv2\pmod8 &2\pmod4&1\pmod4\\
a\equiv3\pmod4 &v_2=3-2v_2(a+1)<0&2\pmod4\\
a\equiv6\pmod8 &2\pmod4&v_2=4-2v_2(a+2)<0
\end{array}
\tag{3}
\]
For example in the third row \(v_2(a-1)=v_2(a^2+1)=0\), and in the last row \(v_2(a^2+4)=3\). These five rows are disjoint and exhaustive.

Call a squared edge weight negative if its valuation at two is negative. Such edges occur only at the two ends of the path and form a matching for \(L\ge3\). Let \(W\) be their product (one if none occur) and \(j\) their number. In \(Q=M/W\), a term that omits a negative edge has a factor of its reciprocal and vanishes modulo two. Thus
\[
 Q\bmod2=x^j g_N(x),
\tag{4}
\]
where \(g_N\) is the unweighted matching polynomial of the remaining path of odd-weight edges after removing the endpoints of all the negative edges. Vertices not on this path are isolated modulo two and have matching polynomial one. In particular \(v(M)=v_2(W)\) by the nonzero coefficient at \(x^j\) in (4). Here the empty path has \(g_0=1\), and \(g_1=1,\ g_N=g_{N-1}+xg_{N-2}\). The powered term \(x^j\) in (4) must have the parity of \(v(M)\). A single negative \(C\), or a negative \(C\) at one end and a negative \(R\) at the other, violates this condition. For all remaining cases \(j\equiv\epsilon\pmod2\). A path with a positive even number of vertices has odd linear coefficient \(N-1\), so it violates (2). For \(N=2k+1\) the middle-vertex decomposition gives
\[
 g_{2k+1}=g_k^2+2xg_{k-1}g_k .
\tag{5}
\]

## Second-coefficient test after normalization

In the cases below with \(N=2k+1\), \(k\ge2\), all remaining odd weights equal one modulo four. Suppose first that there are no negative \(C\) edges. Each undeleted end has a flanking edge of weight two modulo four. A further weight two that is disjoint from the whole odd path contributes zero to the coefficient under consideration, since there are an even number of unit edges. At a deleted \(R\) end the neighboring \(C\) edge becomes available only if \(R\) is omitted. This distinction matters for the following calculation.

If neither \(R\) is negative, or if they are negative and selected, the surviving odd path contributes \(x^j g_{2k+1}\) modulo four. A flanking edge retained outside the path contributes \(2(2k-1)\) to the coefficient at degree \(j+2\), while a flanking edge adjacent to a deleted \(R\) contributes zero because that vertex is gone. If a negative \(R\) is omitted, the correction has the factor \(1/R\). The incident \(C\) is even so the term selecting it still vanishes modulo four. The only correction is therefore \((1/R)x^{j-1}g_{2k+1}\), which vanishes at degree \(j+2\) because the odd-indexed coefficients of \(g_{2k+1}\) are even. Omitting both negative edges also gives zero modulo four.

In particular, with two negative \(R\) edges the flanking correction is zero, and so it is without negative edges because the two contributions cancel. With just one negative \(R\), the correction of the retained flanking edge is two, and the discrepancy in (5) cancels. This leaves a single-negative-\(R\) case that needs a different argument.

With two negative \(C\) edges, each omitted edge has reciprocal divisible by four, and the remainder after deleting their endpoints consists of the interior path on \(L-3\) vertices and isolated leaves. All odd remaining weights are one modulo four. In this case the correction is also zero.

Whenever the correction is zero, \([x^j]Q=1\pmod4\), since all omitted-edge corrections have zero coefficient at that index. The term in (2) forces \(S=x^{(j-\epsilon)/2}g_k\bmod2\) and \(u\equiv1\pmod4\). Yet
\[
 [x^{j+2}](Q-x^j g_k^2)\equiv2[x](g_{k-1}g_k)\equiv2\pmod4.
\tag{6}
\]
The linear coefficient in the product is one when \(k=2\), and \(2k-3\) otherwise.

## Applying the tests

For two regular ends (the first three rows of (3)), let \(b\) denote the number of odd \(C\) edges. Then \(N=L-1+b\). The remaining path has two flanking edges with weight two modulo four: \(C\) at an even-\(C\) end, or \(R\) at an odd-\(C\) end. At an end of degree zero modulo four, the additional weight \(R\equiv2\) lies one step beyond the flank. Its contribution at degree \(j+2\) is \(2(2k)\equiv0\pmod4\), as it is disjoint from every unit edge. Other remaining edges have weight zero modulo four. Thus for even \(L\ge6\) and odd \(L\ge5\), either \(N\) is even or (6) applies, giving irrationality.

For two negative \(R\) edges, \(N=L-1\). Hence odd \(L\ge5\) is covered by (2), and even \(L\ge6\) by (6). For two negative \(C\) edges, \(N=L-3\); odd \(L\ge5\) and even \(L\ge8\) are covered the same way. At \(L=6\) the highest coefficient is
\[
 M_4=I^2(3R_dR_e+C_dR_e+C_eR_d).
\]
Indeed a maximum matching can use both direct leaf edges and a maximum matching on the five internal vertices, or one direct leaf edge and the other center edge, followed by a perfect matching on the remaining four internal vertices. If the two negative \(C\) valuations differ, the minimum valuation on the right is unique and odd, since \(v_2(R_d)=v_2(R_e)=1\) and both \(C\) valuations are even and negative. This contradicts the square requirement for \(M_4\).

For a single negative \(R\) and a regular end, \(N=L-1\) if the regular \(C\) is even, and \(N=L\) otherwise. For odd \(L\ge5\), the only remaining possibility is a regular end of degree \(2\pmod8\). Write \(a\) for the degree at the negative \(R\) end, \(b\) for the regular degree. At odd \(L\) the full path has an even number of vertices and its perfect matching is unique. Its weight has square class \(U_a U_b\) where \(U_x=(x-1)(x^2+1)/(x+1)^2\). Both valuations are even, hence \(m=(L+3)/2\) must be even, i.e. \(L\equiv1\pmod4\). The unit of \(U_b\) is \(5\pmod8\). For \(a\equiv3,7,11,15\pmod{16}\) the unit of \(U_a\) is respectively \(5,3,1,7\), so only \(a\equiv3\pmod{16}\) remains possible.

For even \(L\ge6\), the only surviving possibility with a single negative \(R\) is a regular end having even \(C\). The cancellation in the previous section precludes a conclusion here. 

## Verification

LongBridge.lean checks the square-lift congruence for the second coefficient, the nonvanishing middle-vertex correction and the constraint on the unit factor. The normalization and path selection calculations above are paper proofs. CheckBridge.rs independently runs the matching recurrence at an integral scale and converts the resulting residues back to the valuation normalization. It checks 5,950 inputs, including 945 single-negative-\(R\) cancellations. The finite check uses degrees 3 through 36 and joining lengths 5 through 14.

    rustc --edition=2021 -D warnings -O -C overflow-checks=yes CheckBridge.rs -o checkbridge
    ./checkbridge
    lean +leanprover/lean4:v4.35.0 -t0 -DwarningAsError=true -o LongBridge.olean LongBridge.lean
    leanchecker +leanprover/lean4:v4.35.0 LongBridge

The original source is [Task 3](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-369710/mathdb-369710-solution.tex#L201-L202). The [equal-center proof](../equal-centers/SameDegree.md) separately settles every equal-degree pair. Codex research agents developed and checked this extension. Original additions are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
