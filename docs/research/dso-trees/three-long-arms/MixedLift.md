# Spiders with direct leaves and at least three long arms

Let a spider have center degree $d=r+b$ with $r\ge1$ direct leaves and $b\ge3$ arms of length at least two. If two long arms have equal lengths, the twin-path obstruction proves irrational energy. For the remaining case let the lengths be $2\le n_1<\cdots<n_b$ and write $h_i=n_i-1$, $N=\sum_i n_i$.

## Scale and local evaluation

At rational scale $D_0=6$, the squared weights for internal, terminal, center-to-long-arm and direct leaf edges are
$$
I=9,\quad L=10,\quad
C=\frac{18(d^2+4)}{(d+2)^2},\quad
U=\frac{18(d^2+1)}{(d+1)^2}.
$$
Let $H=(d+1)^2(d+2)^2$. The integral scale $D=6(d+1)(d+2)$ multiplies all these weights by $H$. Denote by $P_D$ the monic reduced matching polynomial at that scale and by $m$ its degree. In the norm criterion for rational energy, replacing $Y$ by $HY$ preserves the norm form of $P_D$ because $H$ is an integer square and the degree is unchanged. Thus Lean can use the integral polynomial $P_D(HY)$ directly with the rational evaluation lemma.

For a pivot $k\in\{1,2,3\}$ and a choice of $z\in\{1,2,4,5\}$ set
$$
q=9^{h_k}z,\quad v=1-q,\quad \lambda=9v,\quad u=v^{-1},\quad Y=u(1+\lambda)^2.
$$
Here $v$ is a 3-adic unit and $Y\equiv1\pmod9$. Thus $Y=A/B$ with $A=(1+\lambda)^2\equiv1\pmod3$, $B=v\equiv1\pmod3$. These rational points are well defined even when $v<0$.

As in the no-direct-leaf proof, the characteristic polynomial of a long arm on $n_i$ vertices evaluated at $X=\sqrt u(1+\lambda)$ is
$$
p_{n_i}(X)=u^{n_i/2}\frac{f_{h_i}}{1-\lambda},
\qquad f_t=q+\lambda^t(v-\lambda^2).
$$
This follows from the two initial values $p_1=X$, $p_2=X^2-10$ and the recurrence $p_n=Xp_{n-1}-9p_{n-2}$. The monic full graph characteristic polynomial at this scale is
$$
X^{r+1}\prod_i p_{n_i}
-rUX^{r-1}\prod_i p_{n_i}
-CX^r\sum_i p_{n_i-1}\prod_{j\ne i}p_{n_j}.
$$
The second term selects a direct edge and the third selects a long center edge. Dividing by $X^{1+r+N-2m}$ gives an identity for the reduced polynomial. The square roots cancel, so the identity applies at the rational values above.

Set $e_i=\min(h_i,h_k)$, $S=\prod_i(f_{h_i}/9^{e_i})$ and $T=\sum_i(9f_{h_i-1}/9^{e_i})\prod_{j\ne i}(f_{h_j}/9^{e_j})$. Both are integers. With $J_0 = Y^m/[(1-\lambda)^b(1+\lambda)^N]$,
$$
P_D(HY)=H^{m-1}9^{\sum_i e_i}J_0 (A_z S-B_zT)
$$
where
$$A_z=H(1-rU/Y),\qquad B_z=\frac{HC}{9u(1+\lambda)}.$$
The rational factor $J_0$ is a 3-adic unit. The coefficients $A_z$ and $B_z$ have denominators prime to three.

## Common valuation and stability across all four parameters

Define the integers
$$
A_*=[(d+1)^2-18r(d^2+1)](d+2)^2,\qquad
B_*=2(d^2+4)(d+1)^2
$$
and let $s=v_3(d+1)$, $t=v_3(r)$, $w=\min(2s,2+t)$. Both integers are divisible by $3^w$, so write $a=A_*/3^w$, $b_0=B_*/3^w$. Since $d^2+4$ is a unit, $v_3(B_*)=2s$. If $b_0$ is a unit, $w=2s$ is even. If $b_0$ is divisible by three, then $2+t<2s$. In that case $d\equiv2\pmod3$, so $d+2$ and $d^2+1$ are units, and the second term of $A_*$ has strictly smaller valuation than its first. Thus $a$ is a unit.

The congruences needed here hold modulo nine after division by $3^w$:
$$ A_z/3^w\equiv a,\qquad B_z/3^w\equiv b_0.$$
Indeed $A_z-A_*$ is $-18r(d^2+1)(d+2)^2(Y^{-1}-1)$, whose valuation is at least $2+t+2$. Also $B_z-B_*=B_*(v/(1+\lambda)-1)$, whose valuation is at least $2s+2$. Since $Y\equiv v\equiv1\pmod9$ and $\lambda\equiv0\pmod9$, the bounds are uniform over the chosen pivot and all four $z$. In particular a cancellation in $A_*$ does not require a stronger stability premise.

As in the long-arm proof, the pair of mod-nine residues for an arm is $(1,1)$ before the pivot, $(1+z,1)$ at the pivot and $(z,0)$ after it. Consequently
$$S\equiv(1+z)z^{b-k},\qquad
T\equiv((k-1)(1+z)+1)z^{b-k}.$$

## Choose an odd-valuation evaluation

If $b_0$ is a unit, $w$ is even. Put $c=a/b_0$ in $\mathbb Z/9\mathbb Z$. For $c\equiv0,1,2\pmod3$, take pivot $k=2,3,1$, respectively. The normalized coefficient after factoring the unit $b_0z^{b-k}$ is
$$ (c-(k-1))(1+z)-1.$$
Here $c-(k-1)\equiv2\pmod3$. One of $z=1,4$ yields residue three or six modulo nine, since $c-(k-1)$ has residue 2,5 or 8. The normalized coefficient has valuation exactly one. The first and third pivot cases use the existing Lean theorems. The second pivot proof here also covers $c=3,6$ modulo nine.

If $b_0$ is divisible by three, $a$ is a unit and we always take $k=1$. After factoring the unit $z^{b-1}$, the expression is $a(1+z)-b_0$. If $w$ is odd, take $z=1$. The expression is a unit, so the total valuation is already odd. If $w$ is even, take $z=2$ or $5$. The residues are $3a-b_0$ and $6a-b_0$, both multiples of three. They differ modulo nine because $a$ is a unit, so at least one has valuation exactly one.

All remaining factors in the identity for $P_D(HY)$ have even valuation, except the explicitly counted $3^w$, since $H$ is a square, $9^{\sum_i e_i}$ is a square and $J_0$ is a unit. Thus every case produces a nonzero value of odd valuation. The norm criterion forbids it at $Y\equiv1\pmod3$. This proves irrational energy for all spiders with a direct leaf and at least three long arms.

## Formal verification

MixedLift.lean imports the published Lift module. It proves the coefficient factorization, invariance of the norm under substitution $Y\mapsto HY$, all four parameter choices with the required parity and the obstruction via Lift.evaluation. Its graph theorem assumes a finite acyclic graph, the Hermitian matrix property, an edge with integral squared weight at the chosen positive scale, a monic integral $P_D$ with nonzero constant term, the matching characteristic identity and MixedLift.reduction. The latter is the rational evaluation identity with the reduced residues for any common factor $3^w$ of $A_*, B_*$. These premises follow from the exact graph calculation above. In particular the actual scale is $D=6(d+1)(d+2)$.

For the normalization in Lean, set
$$K=(m-1)v_3((d+1)(d+2))+\sum_i e_i+\lfloor w/2\rfloor.$$
Then $P_D(HY)/9^K$ equals $3^{w\bmod2}$ times $(A_z/3^w)S-(B_z/3^w)T$ times a rational unit. First clear all denominators using an integer $J$ prime to three. Then multiply $J$ by the inverse residue of the unit modulo nine. This gives precisely the layer hypothesis with an integer numerator $R$ and the prescribed residue. A factorization supplied to the Lean reduction cannot have $w>\min(2s,2+t)$, by the proof that at least one of the two normalized coefficients is a unit. If it has smaller $w$, the same argument simply leaves extra factors of three in both residues.

Use the existing dependencies on the Lean search path.

    lean +leanprover/lean4:v4.35.0 --trust=0 -j2 -DwarningAsError=true -o MixedLift.olean MixedLift.lean
    leanchecker +leanprover/lean4:v4.35.0 MixedLift

The separate Rust check builds each tree, computes degrees and all matching coefficients by subtree recursion, and evaluates the whole polynomial with an exact denominator that is prime to three. It tests degrees 4 through 30 and three through seven distinct longer arms. It retains cases where the modulus fits the chosen integer bound. In 386 retained cases at least one candidate had the required valuation, including 214 with both odd and even long-arm lengths. The counts by the three pivots with unit $b_0$ and the last case with nonunit $b_0$ were 216, 131, 10 and 29.

    rustc --edition 2021 -D warnings -O -C overflow-checks=yes CheckMixed.rs -o check-mixed
    ./check-mixed

The one- and two-long-arm cases are outside the scope of this proof. [Original tree question](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-369710/mathdb-369710-solution.tex#L201-L202)

The [norm theorem](https://github.com/ElonSG/trureturing/blob/f9585c9bc3fa61e3fd4486c2b2ca7126e75eb54a/docs/research/dso-trees/spider-norm/SpiderProof.md#L9-L26), [long-arm proof](https://github.com/ElonSG/trureturing/blob/f9585c9bc3fa61e3fd4486c2b2ca7126e75eb54a/docs/research/dso-trees/all-long-arms/Lift.md) and [twin-arm theorem](https://github.com/ElonSG/trureturing/blob/f9585c9bc3fa61e3fd4486c2b2ca7126e75eb54a/docs/research/dso-trees/TwinArms.lean#L174-L191) provide the previous steps used here. Combined with the long-arm result, this proves irrationality whenever at least three arms have length at least two. Codex research agents developed and checked the proof and computation. Original work in these three files is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
