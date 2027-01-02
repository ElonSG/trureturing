# Every four-arm spider has irrational diminished Sombor energy

Let a tree consist of four paths of positive edge lengths $n_1,n_2,n_3,n_4$ joined at one common endpoint, with no other vertices shared. The lengths may coincide. Its diminished Sombor matrix has entry $\sqrt{a^2+b^2}/(a+b)$ on an edge with endpoint degrees $a,b$, and zero off the edges. Its energy is the sum of absolute eigenvalues with multiplicities.

**Theorem.** The energy of this tree is irrational for every choice of the four lengths.

## Two necessary conditions

Scale the matrix by $D/\sqrt2$, with $D$ chosen so every squared edge weight $u_e$ is integral. Put $m$ equal to the maximum matching size, and let $M_k$ be the sum of the products of the squared edge weights over all size-$k$ matchings. Let $P(Y)=\sum_{k=0}^m(-1)^k M_kY^{m-k}$. A determinant expansion gives the characteristic polynomial $X^{|V|-2m}P(X^2)$ of the scaled matrix. Each nonzero permutation term consists of disjoint edge transpositions and fixed points, since a longer cycle would give a cycle in the tree. In particular $P$ is monic of degree $m$ and its constant term is $(-1)^m M_m\ne0$.

The forest norm condition in the companion proof implies that rational energy forces integral polynomials $A,B$ with
$$P(Y)=Y^{m\bmod2}A(Y)^2-2Y^{(m+1)\bmod2}B(Y)^2.$$
Thus $M_m=2^{m\bmod2}t^2$ for an integer $t$. Also $M_1$ must be even, since modulo two the polynomial is a square times $Y^{m\bmod2}$, with no term of degree $m-1$.

## No direct leaf

Suppose all four lengths are at least two. Use $D=6$. The squared weights on the center edge, the leaf edge and the other edges of an arm are respectively $10,10,9$. Modulo three these become $1,1,0$. Let $j$ count the arms of length two.

Write $W(z)=\sum_k M_k z^k$. Modulo three, a matching avoiding the center may choose any subset of the four leaf edges. If a center edge of an arm longer than two is chosen, all four leaf edges are still available. If a center edge of a length-two arm is chosen, exactly three leaf edges remain available. Hence
$$
\begin{aligned}
W(z)&\equiv(1+z)^4+(4-j)z(1+z)^4+jz(1+z)^3\
&=(1+z)^3(1+5z+(4-j)z^2) \pmod3 .
\end{aligned}
$$
Since $P(Y)=Y^m W(-1/Y)$, this is the polynomial identity
$$
Y^{\max(5-m,0)}P(Y)
\equiv Y^{\max(m-5,0)}(Y-1)^3\big((Y-1)(Y-4)-j\big)\pmod3.
$$
The extra power on the left handles $m=4$ without negative exponents. The factor in parentheses is $(Y-1)^2-j$ modulo three. Consequently the root at $Y=1$ has multiplicity five for $j=0,3$, and three for $j=1,2,4$.

This is incompatible with the norm condition. For arbitrary nonnegative exponents $a,b$, if $Y^a A^2-2Y^b B^2$ vanishes at one over $\mathbb F_3$, then $A(1)^2=2B(1)^2$. Since two is a nonsquare, both values vanish. Dividing out $(Y-1)^2$ leaves an expression of the same form. Repetition shows that any finite multiplicity at one must be even. Multiplying by any power of $Y$ does not change it. This proves the assertion for all lengths at least two, independent of their parity.

## At least one direct leaf

Let $l\ge1$ count arms of length one. Let $s$ count odd arms of length at least three and $e=4-l-s$ count even arms. Put $R=\sum_i\lfloor n_i/2\rfloor$. Use $D=30$. The squared weight on a direct center-to-leaf edge is $306$. Every other arm has center and leaf weights $250$ and internal weights $225$.

The first matching sum is
$$M_1=306l+500(4-l)+225\sum_{n_i\ge2}(n_i-2).$$
Its parity equals that of $s$, so odd $s$ is excluded. The remaining possibilities are $s=0,2$.

Without a center edge, the maximum matching size is $R$, by matching the four disjoint paths after deleting the center. A center edge adds one edge, and choosing a direct leaf leaves all other paths intact. Hence $m=R+1$. Every maximum matching must use one center edge. Selecting an even arm of length $2r$ would leave $2r-1$ vertices on that arm, reducing its available internal matching size by one. Therefore the selected center edge belongs to a direct leaf or to an odd arm.

An even arm of length $2r$ with no chosen center edge has a unique perfect matching of weight $250\cdot225^{r-1}$. For a long odd arm of length $2u+1$, with no chosen center edge, there are $u+1$ maximum matchings. The unmatched vertex can be any odd position, numbering vertices from the center outward. Leaving the leaf unmatched gives $225^u$ and each other choice gives $250\cdot225^{u-1}$. The sum is $25\cdot225^{u-1}v$, where $v=9+10u$. If its center edge is chosen, the remaining $2u$ vertices have a unique perfect matching. Including that center edge, the weight is $250^2\cdot225^{u-1}$.

Write $w=R-e-s\ge0$ and $v_i=9+10u_i$ for the long odd arms. Summing over the eligible center edges gives
$$
M_m=250^e225^w25^s
\left(306l\prod_i v_i + 2500\sum_i\prod_{j\ne i}v_j\right).
$$
Empty products are one and an empty sum is zero.

For $s=0$ this is $250^{4-l}225^w306l$. The prime 17 divides it exactly once, since $306=17\cdot18$ and $1\le l\le4$. This excludes both a square and twice a square.

For $s=2$ let $a,b$ be the two values $v_i$. The bracket is $B=306lab+2500(a+b)$. If $l=1$, then $e=1$ and $B\equiv1\pmod5$ because $a,b\equiv-1\pmod5$. The valuation at five of $M_m$ is $3+2w+4$, which is odd.

If $l=2$, then $e=0$ and $M_m=(15^w\cdot25)^2 B$. The odd integers $a,b$ give
$$B=612ab+2500(a+b)\equiv4\pmod8,\qquad B\equiv2\pmod5.$$
A square is impossible modulo five, and twice a square is impossible modulo eight. Removing the square factor preserves either required form. If $d^2B=ct^2$ with $c=1,2$ and $d\ne0$, then $d^2\mid(ct)^2$, hence $d\mid ct$. Writing $ct=dz$ gives $cB=z^2$. When $c=2$, $z$ is even, so $B$ is twice an integer square.

This exhausts the four-arm spiders.

## Verification

FourArms.lean imports the earlier SpiderNorm and EdgeScale modules. FourArms.no_direct proves the mod-three obstruction for every $j$ from zero to four. FourArms.direct proves the constant-term obstruction for the two even values of $s$ in the direct-leaf case, and FourArms.odd_long checks the first matching sum parity. FourArms.irrational combines the cases with the graph-level spectral results. Its hypotheses include the characteristic identity and the applicable coefficient or reduction identity. The graph-to-polynomial calculations above are written proofs.

With the earlier modules built and on the Lean search path, use

    lean +leanprover/lean4:v4.35.0 --trust=0 -j2 -DwarningAsError=true -o FourArms.olean FourArms.lean
    leanchecker +leanprover/lean4:v4.35.0 FourArms

The original question is [Task 3, lines 201–202](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-369710/mathdb-369710-solution.tex#L201-L202). The definition is from [Movahedi, p. 2](https://arxiv.org/pdf/2508.06531v1#page=2). The proof uses the companion forest norm and odd matching coefficient results. The unrestricted assertion for trees remains open.

The [forest norm derivation](https://github.com/ElonSG/trureturing/blob/5a85714df92c183f71e036db2f9da7be1f0e2e6d/docs/research/dso-trees/spider-norm/SpiderProof.md#L9-L26) and [odd coefficient theorem](https://github.com/ElonSG/trureturing/tree/5a85714df92c183f71e036db2f9da7be1f0e2e6d/docs/research/dso-trees/odd-matchings) are the earlier arguments used here. The new proof supersedes the restriction to the particular four-arm family in that norm derivation.

The independent finite check constructs each tree from its lengths and computes weighted matching sums from the leaves up. Run `rustc -O -C overflow-checks=on Check.rs -o check && ./check`. Among the 210 unordered length choices from one to seven, the counts are 126 without direct leaves, 44 with direct leaves and even \(s\), and 40 with direct leaves and odd \(s\).

Codex research agents developed and independently checked the arguments and computations. Original additions in these three files are released under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
