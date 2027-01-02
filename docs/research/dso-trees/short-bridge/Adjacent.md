# Local restrictions for adjacent centers

Let \(d,e\ge3\) be the degrees of two adjacent centers with respectively \(d-1,e-1\) direct leaves. Put
\[
 A_a=\frac{(a-1)(a^2+1)}{(a+1)^2},\qquad
 C=\frac{d^2+e^2}{(d+e)^2},\qquad A=A_d,\quad B=A_e .
\]
The diminished Sombor matrix has a zero eigenspace containing the vectors supported on either leaf set with sum zero. The four remaining dimensions are spanned by the center vectors and the normalized constant vectors on the leaf sets. The restriction is a path with squared weights \(A,C,B\). Its characteristic polynomial is \(X^4-(A+B+C)X^2+AB\). The two positive eigenvalues \(x,y\) therefore satisfy
\[
 (x+y)^2=A+B+C+2\sqrt{AB}.
\]
Consequently the energy is rational if and only if
\[
 AB\in\mathbb Q^2,\qquad F=A+B+C+2\sqrt{AB}\in\mathbb Q^2.
\tag{1}
\]
Here square roots of positive rationals denote their positive real values. Necessity follows because \((x+y)^2\) rational implies \(\sqrt{AB}\) rational. Under the first condition put \(z=\sqrt{B/A}\in\mathbb Q\). Then \(F=A(1+z)^2+C\).

## The binary test

For nonzero rational \(q\), write \(v=v_2\) and \(u(q)=2^{-v(q)}q\), its unit part at two. A square has even valuation and unit one modulo eight. The center weight data are
\[
\begin{array}{c|r|c}
 a & v(A_a)&u(A_a)\bmod8\\\hline
0,2,4,6\bmod8&0&7,5,3,1\\
1\bmod4&v(a-1)-1&\displaystyle\frac{a-1}{2^{v(a-1)}}\frac{a^2+1}{2}\\
3,7,11,15\bmod16&2-2v(a+1)&5,3,1,7 .
\end{array}
\tag{2}
\]
The odd part of the denominator is a square and contributes one modulo eight. For odd \(d,e\), \(v(C)=1-2v(d+e)\) and \(u(C)\equiv1\pmod4\). When \(v(d)\ne v(e)\), \(v(C)=0\), with unit five modulo eight if the valuation difference is one and one otherwise. If \(v(d)=v(e)\), divide \(d,e\) by their common power of two to use the odd pair rule.

The following restrictions are necessary under (1), up to interchange of the two centers.

1. **Both even.** Their units in (2) must agree, so \(d\equiv e\pmod8\). Equal binary valuations would make \(C\) have negative odd valuation, while \(A(1+z)^2\) has nonnegative valuation. Thus both degrees must be divisible by eight and \(v(d)\ne v(e)\). Here \(u(A)=7\) modulo eight. Since \(z\) is a unit, \(A(1+z)^2\) contributes four modulo eight if \(v(1+z)=1\) and zero otherwise. Hence \(v(1+z)=1\) when \(|v(d)-v(e)|=1\), and \(v(1+z)\ge2\) when the difference is larger.

2. **Both odd and one is one modulo four.** If both are one modulo four, \(C\) has valuation \(-1\) and dominates, impossible. Let \(d\equiv3\), \(e\equiv1\pmod4\), \(s=v(d+1)\), \(b=v(e-1)\). Equality of valuation parities forces \(b\ge3\) odd. The valuation of \(z\) is positive, so \(A(1+z)^2\) has valuation \(2-2s\). If \(s\le b\), \(v(d+e)\ge s\), giving a uniquely lowest valuation for \(C\), which is odd. Thus \(s>b\) and \(v(d+e)=b\). Now \(s\ge4\) and \(u(A)\equiv7\). If \(s>b+1\), the correction from \(C\) vanishes modulo eight after normalization. Consequently \(s=b+1\), and \(u(B)\equiv7\) by the first condition in (1).

3. **Both three modulo four.** Write \(s=v(d+1)\ge v(e+1)\). If the inequality is strict, the term \(A(1+z)^2\) has valuation \(2-2s\le-4\), with unit three or seven, and \(v(C)=-1\). Thus \(v(d+1)=v(e+1)=s\). Put \(h=v(1+z)\ge1\). The valuation \(2-2s+2h\) must be less than \(-1\), so \(h\le s-2\). If \(h<s-2\), the unit remains three or seven. If \(h=s-2\), the correction from \(C\) is two modulo eight since \(u(C)\equiv1\pmod4\). This excludes \(s=3\), when the unit was three. Hence \(s\ge4\) and \(h=s-2\).

4. **One odd and one even.** Let \(d\) be odd. If \(d\equiv3\pmod4\), \(A(1+z)^2\) has valuation \(2-2s\) with \(s=v(d+1)\), whereas \(C\) is a unit. For \(s\ge3\), the unit three or seven of \(A\) is unchanged. For \(s=2\), adding \(C\) adds four modulo eight to the unit of \(A\). This requires \(d\equiv3\pmod{16}\) and \(e\equiv2\pmod8\). If \(d\equiv1\pmod4\), then \(v(A)\) must be even, so \(v(d-1)\) is odd and at least three. The terms \(A\) and \(2\sqrt{AB}\) vanish modulo four, while \(B+C\equiv2\pmod4\) when \(e\equiv2\pmod4\). Thus \(e\equiv0\pmod4\). More precisely, write \(v(d-1)=2h+1\), \(v(e)=t\), \(u(A)=a\), \(u(B)=b\), and \(\sqrt{ab}=z_0\). Then
\[
 F=e\left(\frac{e^2+3}{(e+1)^2}-\frac{2d}{(d+e)^2}\right)+2^{h+1}z_0+2^{2h}a .
\]
The parenthesis is one modulo eight. This supplies a further square test on these remaining pairs.

## Other primes

If an odd prime \(p\) divides \(d+1\) but neither \(e+1\) nor \(d+e\), the unique term of negative valuation in \(F\) is \(A\), with unit square class \(-1\) modulo \(p\). It follows that \(p\equiv1\pmod4\). If \(p\) divides \(d+e\) but divides none of \(d,e,d+1,e+1\), the same argument for \(C\) gives \(p\equiv1,7\pmod8\). In both cases the cross term has strictly higher valuation than the dominant term. The first assertion also applies with \(d,e\) interchanged.

For \(p=3\), the residue types of \(d,e\) give additional restrictions. In this paragraph valuations and unit parts refer to three. For \(a\equiv0\pmod3\), \(A_a\) is a unit congruent to two. For \(a\equiv1\pmod3\), \(A_a\) has positive valuation. For \(a\equiv2\pmod3\), its valuation is \(-2v_3(a+1)\) and its unit is two. The pair \((1,1)\) is impossible because \(C\equiv2\pmod3\) and the other terms have positive valuation. The pair \((0,2)\) has a unique dominant term of unit two. For \((1,2)\), \(C\) also has negative valuation and unit two, so its valuation must agree with the dominant endpoint's valuation. Thus \(v_3(d+e)=v_3(e+1)\) if \(e\equiv2\pmod3\). For \((2,2)\), \(C\) is a unit congruent to two. Unequal valuations of \(A,B\) again give a unique dominant term of unit two, so \(s=v_3(d+1)=v_3(e+1)\). The term \(A(1+z)^2\) has unit two and valuation \(2v_3(1+z)-2s\). It must have valuation zero, forcing \(v_3(1+z)=s\).

These tests are necessary restrictions, leaving some infinite residue classes. They do not settle the unrestricted adjacent-center case.

## A pair separating the tests

For \(d=307,e=378\), the numerators of \(A_d,A_e\) are \(28840500,53867645\), whose product is \(39415350^2\). The numerator of \(F\) after multiplication by the square \(((d+e)(d+1)(e+1))^2\) is \(8662705345477405092\). It has binary valuation two and unit one modulo eight, so the binary test permits it. But its residue modulo five is two, which is nonsquare. This illustrates that the product square and the binary test do not suffice.
