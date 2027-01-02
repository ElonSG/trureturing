# Short paths between two centers

Take a tree with two centers of degrees \(d,e\ge3\), joined by a path of length \(L\). Each center has only direct leaves outside that path. The adjacent case is treated in Adjacent.md. The results below describe necessary conditions for rational energy for \(L=2,3,4\), and specify the unresolved cases.

Use the notation \(R_a=18(a-1)(a^2+1)/(a+1)^2,\ C_a=18(a^2+4)/(a+2)^2,\ I=9\), at scale \(6A/\sqrt2\) for the diminished Sombor matrix \(A\). The weighted matching polynomial \(M\) is the path matching polynomial with these squared edge weights in order
\[
 R_d,\ C_d,\ \underbrace{I,\ldots,I}_{L-2},\ C_e,\ R_e .
\]
Each direct leaf set contributes the sum \(R_a\) because a matching selects at most one edge from that set. The forest norm theorem gives \(M=U^2+2xV^2\) with rational polynomial factors. For integral weights at two the factors are integral at two as well, since an odd scale multiplier suffices to clear the remaining denominators. The rank-two or rank-three equations are
\[
 M_1=2a+2b^2,\quad M_2=a^2+4bc,\quad M_3=2c^2,
\tag{1}
\]
with \(c=0\) for rank two. They follow by writing \(U=1+ax,\ V=b+cx\); the two summands have distinct degree parity, so higher terms are impossible.

For a negative binary valuation, call the weight nonintegral. Only \(R_a\) at \(a\equiv3\pmod4\) or \(C_a\) at \(a\equiv6\pmod8\) can be nonintegral, with valuations \(3-2v_2(a+1)\) and \(4-2v_2(a+2)\) respectively. All other weights have the following residues modulo four.
\[
\begin{array}{c|cc}
a&R_a&C_a\\\hline
0\bmod4&2&2\\
1\bmod4&0&2\\
2\bmod8&2&1\\
3\bmod4&\text{nonintegral}&2\\
6\bmod8&2&\text{nonintegral}
\end{array}
\]
If \(m_0\) is the lowest coefficient valuation of \(M\), then \(2^{-m_0}M\) modulo two is a square or \(x\) times a square according as \(m_0\) is even or odd. Indeed \(m_0=\min(2v_2(U),1+2v_2(V))\), taking the minimum coefficient valuation for each polynomial. The two terms cannot cancel because their valuations have opposite parity. For disjoint nonintegral edges, the minimum is the sum of their valuations. In the normalized reduction only matchings using all these edges survive. In particular, if \(j\) counts them, the coefficient at degree \(j\) is odd, so \(j\equiv m_0\pmod2\). This immediately excludes a single nonintegral \(C\) edge or a combination of nonintegral \(R,C\) edges.

## Length two

Here \(m=2\) and
\[
 M_1=R_d+C_d+C_e+R_e,\qquad
 M_2=R_dR_e+R_dC_e+C_dR_e .
\]
When \(C_d,C_e\) both have negative valuation, the two edges are adjacent and cannot both be selected. If their valuations differ, the unique lowest term in \(M_1\) has even negative valuation, and the normalized reduction starts at degree one. This violates the parity rule. Thus if both occur their valuations must be equal. In the case of one nonintegral \(R\) and a regular other end (all weights there integral), that other end must have even \(C\), since after deleting the \(R\) edge the reduced matching polynomial of the remainder is \(1+C x\bmod2\), and this must be a square.

For one nonintegral \(R_d\), put \(s=v_2(R_d)\le-1\), which is odd. The other end has regular even \(C_e\), and \(v_2(M_2)\ge s+1\), so \(v_2(a)\ge(s+1)/2\). If \(s\le-3\), then \(M_1/2-a\) has leading term \(R_d/2\), and the correction has relative valuation at least three. Its unit is therefore three or seven modulo eight, impossible for \(b^2\). Thus \(s=-1\).

For \(e\equiv0\pmod4\), \(R_e+C_e\) is divisible by eight, so \(M_2=R_d(R_e+C_e)+C_dR_e\) has valuation at least two. Now \(v_2(a)\ge1\), and the unit of \(M_1/2-a\), which has valuation \(-2\), is the unit of \(R_d\) plus four modulo eight, since \((C_d+R_e+C_e)/2\) is odd. This requires \(d\equiv3\pmod{16}\). For \(e\equiv1\pmod4\), \(R_e+C_e\) has valuation one and \(a\) is a unit. The correction to the unit of \(M_1/2-a\) is then four modulo eight, so \(d\equiv3\pmod{16}\). In this case \(2R_d\equiv5\pmod8\) and \(C_e/2\equiv5\pmod8\), yielding \(M_2\equiv1+5R_e/2\pmod8\). For this to be square \(v_2(R_e)\ge4\), or equivalently \(e\equiv1\pmod{16}\).

For two nonintegral \(R\)'s, suppose \(s=v_2(R_d)<s'=v_2(R_e)\). Then \(s\le-3\), \(s'-s\) is even, and \(v_2(a)=(s+s')/2\) because the product \(R_dR_e\) uniquely dominates in \(M_2\). The leading term in \(M_1/2-a\) is \(R_d/2\). The relative valuations of \(R_e/2\) and \(a\) are \(s'-s\) and \(1+(s'-s)/2\), respectively. If \(s'-s=2\), both corrections contribute four modulo eight, so they cancel. Otherwise both vanish modulo eight. The unit of the result remains three or seven, impossible. Thus two nonintegral \(R\)'s must have equal valuation.

For two regular ends \(M_1\) must be even, so both \(C\)'s have the same parity. If both are odd, the center degrees are two modulo eight. At those degrees \(R_a\equiv2\pmod8\), and \(C_a\) is one modulo eight for \(a\equiv2\pmod{16}\) or five for \(a\equiv10\pmod{16}\). Then \(M_2\equiv0\pmod8\), hence \(4\mid a\) in (1). The sum \(M_1\) must be zero or two modulo eight, and this forces the two center degrees to differ modulo sixteen.


If both regular \(C\)'s are even, there is a further exclusion. For a degree zero modulo four, write \(R_a=2r_a\), \(C_a=2q_a\) with \(r_a\equiv3\) and \(q_a\equiv1\pmod4\). For two such ends, \(M_2/4\equiv3\pmod4\), since the three summands give \(9+3+3\). If just one end has degree zero modulo four and the other is one modulo four, the same residue results. Indeed the term \((R_d+C_d)R_e\) is divisible by \(16\) since \(R_d+C_d\equiv0\pmod8\), \(4\mid R_e\), and the remaining term is \(R_d C_e\).

For two degrees one modulo four, both \(C\)'s are two modulo eight and both \(R\)'s are divisible by four. If just one \(R\) has valuation two, the terms in \(M_2\) have a unique lowest valuation three. Otherwise \(M_2\equiv0\pmod{16}\) and \(M_1\equiv4\pmod8\). By (1) this would imply \(4\mid a\) and \(b^2\equiv2\pmod4\), impossible. Thus the only regular pair left has degrees two and ten modulo sixteen, in either order.

The remaining possibilities are two nonintegral \(R\) edges of equal valuation, one nonintegral \(R_d\) with \(d\equiv3\pmod{16}\), \(e\equiv0\pmod4\) or \((d,e)\equiv(3,1)\pmod{16}\), two nonintegral \(C\) edges of equal valuation, or two regular ends of degrees two and ten modulo sixteen. The cases are stated up to interchanging the centers.

## Length three

Now \(M_3=IR_dR_e\) must be twice a square. A pair of nonintegral \(C\)'s is excluded because \(v_2(M_3)=2\). A pair of nonintegral \(R\)'s or a single nonintegral \(R\) with regular even \(C\) at the other end leaves the internal edge of weight \(I\), giving an odd linear coefficient after removing the forced power of \(x\) in the reduction. This is impossible for a square. A single nonintegral \(R\) with regular odd \(C\) at the other end makes \(v_2(M_3)\) even.

Thus both ends must be regular. Since \(I\) is odd, \(M_1\) even requires exactly one odd \(C\). Write \(d\equiv2\pmod8\) for that end. Since \(v_2(R_d)=1\), the other end must have even valuation of \(R_e\), so \(e\equiv1\pmod4\) and \(v_2(e-1)=2h\), \(h\ge1\). The condition \(M_3=2c^2\) requires \(v_2(c)=h\), and \(u(R_e)=5\pmod8\) for the unit after removing powers of two, since \(R_d/2\equiv5\pmod8\). Therefore \((e-1)/2^{2h}\equiv1\pmod8\) for \(h=1\) and \(5\pmod8\) for \(h\ge2\).

Directly,
\[
 M_2=R_d(I+C_e+R_e)+C_d(C_e+R_e)+IR_e.
\]
The first coefficient satisfies \(M_1\equiv2\pmod8\) precisely when either \(d\equiv2\pmod{16}\) and \(h=1\), or \(d\equiv10\pmod{16}\) and \(h\ge2\). Indeed \(C_e\equiv10\pmod{16}\), \(R_e\equiv4\pmod8\) for \(h=1\) and zero otherwise, and \(C_d\) is respectively one or five modulo eight. In either case \(M_2\equiv8\pmod{16}\) for \(d\equiv2\pmod{16}\) and \(M_2\equiv0\pmod{16}\) for \(d\equiv10\pmod{16}\). To check the latter residues, the coefficient of \(R_e\) in \(M_2\) is divisible by four. The remaining expression is \(R_d(I+C_e)+C_d C_e\), where \(R_d\equiv10\pmod{16}\) and \(C_d\equiv1\) or \(5\pmod8\), as appropriate.

The second coefficient in (1) forces \(a\) even and indeed divisible by four, since \(c\) is even and \(M_2\equiv0\pmod8\). The first coefficient is two or six modulo eight, hence \(b\) is odd and \(M_1\equiv2\pmod8\). Thus the two cases above are necessary. In the first, \(e\equiv5\pmod{32}\); in the second, \(v_2(e-1)=2h\ge4\) and \((e-1)/2^{2h}\equiv5\pmod8\). These conclusions are consistent with \(4bc\equiv8\) for \(h=1\) and zero for \(h\ge2\).


## Length four

Here \(M_3=I(R_dC_e+2R_dR_e+C_dR_e)\). With one nonintegral \(R_d\) and a regular odd \(C_e\), the surviving odd path has four vertices and its linear coefficient is odd. With regular even \(C_e\), the lowest term in \(M_3\) is \(IR_dC_e\) of even valuation, excluding it. A pair of nonintegral \(R\)'s or a pair of nonintegral \(C\)'s is left open.

For regular ends \(M_1\) even requires equal parity of \(C_d,C_e\). If both are odd, \(M_3\equiv4\pmod8\), impossible. If both are even, one degree zero modulo four and the other one modulo four gives \(v_2(M_3)=2\), also impossible. For two degrees zero modulo four write \(R_a=2r_a,\ C_a=2q_a\); then \(r_a\equiv3,\ q_a\equiv1\pmod4\). Hence
\[
 M_1/2\equiv1\pmod4,\qquad
 M_2=(R_d+C_d)(R_e+C_e)+I(2R_d+2R_e+C_d+C_e)\equiv4\pmod8.
\]
The bracket in \(M_3/4\) is \(r_dq_e+2r_dr_e+q_dr_e\equiv0\pmod4\), so \(4\mid c\) follows from (1). This forces \(a\equiv2\pmod4\) and \(b^2\equiv3\pmod4\), a contradiction.

For two degrees one modulo four \(C_a\equiv10\pmod{16}\), \(R_a\equiv0\pmod4\). Then \(M_2\equiv8\pmod{16}\), and \(M_3\equiv0\pmod8\) gives \(c\) even. Thus \(c\) must be two modulo four, and \(M_3\equiv8\pmod{16}\). This requires exactly one of \(R_d,R_e\) to have valuation two. Accordingly one of the degrees is five modulo eight and the other one modulo eight.

The remaining regular case is the pair of degrees one and five modulo eight, up to interchange.

## Verification

Short.lean verifies the finite coefficient obstructions, the distinct residue classes of the even endpoints in the adjacent case, and the explicit adjacent pair. Small.rs independently calculates the length-three coefficients by the path recurrence and tests the degree-three equations modulo sixteen on 775 pairs with \(d\equiv2\pmod8\), \(e\equiv5\pmod{16}\). Exact.rs tests the exact adjacent square condition on the pairs with \(3\le d<e\le1000\). It also tests the degree-two necessary conditions for length two and the leading-coefficient condition for lengths three and four on \(3\le d<e\le20\). The finite scans found no rational adjacent case and no pair within the smaller range satisfying those stated necessary conditions. The coefficient equations and valuation arguments outside the Lean lemmas are proved above.

    rustc --edition=2021 -D warnings -O -C overflow-checks=yes Small.rs -o small
    ./small
    rustc --edition=2021 -D warnings -O -C overflow-checks=yes Exact.rs -o exact
    ./exact
    lean +leanprover/lean4:v4.35.0 -t0 -DwarningAsError=true -o Short.olean Short.lean
    leanchecker +leanprover/lean4:v4.35.0 Short

## Audit changes

The leaf sum of an endpoint of degree two modulo eight is ten modulo sixteen, hence two modulo eight. The inner edge at every odd endpoint is ten modulo sixteen. At an endpoint of degree \(2+8k\), the inner edge weight is \(9(1+4k+8k^2)/(1+2k)^2\), so modulo eight it is one for even \(k\) and five for odd \(k\). These facts are direct reductions after cancelling the even denominator factors in the exact weight formulas.

The length-three table retains two cases. The distinction comes from whether \(R_e\) is four or zero modulo eight. In the length-two case, two regular ends with even inner weights are now excluded. The two nonintegral leaf sums must have equal valuation. A single nonintegral leaf sum can survive only in the two degree classes stated in Short.md. The length-four restrictions and adjacent binary, ternary and isolated-prime conditions remain valid. Their proofs now state which normalizations preserve the unit comparison.

The audit program recomputes weight valuations and units from the original degree-pair formula and obtains the matching coefficients from a path recurrence. It tests 128 endpoint values, 16,384 adjacent pairs and 6,400 pairs with regular endpoints. The finite range covers all residues modulo sixteen for the regular congruences. Its length-two nonintegral test checks 2,389 pairs by scanning normalized coefficients modulo thirty-two and searching over modular square roots. This verifies the stated restrictions on the sampled cases, while Short.md supplies the general valuation proof.

    rustc --edition=2021 -D warnings -O -C overflow-checks=yes Audit.rs -o audit
    ./audit

The [adjacent-center note](Adjacent.md) gives the exact two-square test at length one. The [long-bridge note](../long-bridge/LongBridge.md) handles longer joining paths. Codex research agents developed and independently checked these extensions. Original contributions are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
