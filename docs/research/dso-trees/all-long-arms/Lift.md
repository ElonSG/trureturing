# Every spider without a direct leaf

Let the center have degree $d\ge3$ and let its arm lengths in edges be $n_i\ge2$. Equal arm lengths are covered by the preceding twin-arms theorem, so it suffices to consider distinct lengths, ordered $n_1<n_2<\cdots<n_d$. No parity condition is needed. Write $N=\sum_i n_i$ and $m$ for the matching number.

At scale $D/\sqrt2$, the squared weights are $C=D^2(d^2+4)/(2(d+2)^2)$ at the center, $I=D^2/4$ on internal edges and $L=5D^2/18$ at a leaf. Choose $D$ divisible by $2(d+2)$ and by six. Let $P(Y)$ be the monic integral matching polynomial of degree $m$, so the characteristic polynomial is $X^{1+N-2m}P(X^2)$. The forest norm theorem requires
$$P(Y)=Y^{m\bmod2}A(Y)^2-2Y^{(m+1)\bmod2}B(Y)^2.$$
In particular at any rational $Y$ with numerator and denominator both congruent to one modulo three, if $P(Y)\ne0$ its 3-adic valuation must be even. To see this, clear rational denominators by a square and a 3-adic unit. Both terms have the same unit square-class coefficients as $a^2-2b^2$ modulo three. A zero modulo three forces both $a$ and $b$ to vanish modulo three, so repeated division by nine proves that any nonzero valuation is even.

## Closed form of an arm

Let $T_n(X)$ be the weighted characteristic polynomial of the path on the last $n$ vertices of an arm (including the leaf), so
$$T_0=1,\ T_1=X,\ T_2=X^2-L,\ T_n=XT_{n-1}-IT_{n-2}\quad(n\ge3).$$
For nonzero rational $\lambda$ different from 1 put $u=I/\lambda$, $Y=u(1+\lambda)^2$. If $u>0$ one may set $\beta=\sqrt u$ and $X=\beta(1+\lambda)$, but the identities also hold formally over any characteristic-zero extension with $\beta^2=u$.

Since $L/I=10/9$, define
$$f_b=1-\lambda/9+\lambda^b(\lambda/9-\lambda^2).$$
Then for $n\ge1$,
$$T_n(X)=\frac{\beta^n f_{n-1}}{1-\lambda}.$$
At $n=1$, $f_0=1-\lambda^2$ gives $T_1$. At $n=2$, multiplication by $1-\lambda$ verifies $T_2$. The two geometric sequences in $f_{n-1}$ satisfy the recurrence, because $\beta$ and $\beta\lambda$ have sum $X$ and product $I$.

Taking the center-avoiding and center-using cases of the matching polynomial yields
$$
P(Y)=\frac{u^m(1+\lambda)^{2m-N}}{(1-\lambda)^d}
\left(\prod_i f_{n_i-1}-\rho\sum_i f_{n_i-2}\prod_{j\ne i}f_{n_j-1}\right),
\qquad \rho=\frac{C}{u(1+\lambda)}.
$$
Indeed the characteristic polynomial of the whole tree is $X\prod_iT_{n_i}-C\sum_iT_{n_i-1}\prod_{j\ne i}T_{n_j}$, and dividing by $X^{1+N-2m}$ gives the identity. Here $n_i-1\ge1$, which is why the arm count never needs $f_{-1}$.

## Select an integer parameter

Write $b_i=n_i-1$. Choose an index $k\in\{1,2,3\}$ as specified below and let $n=b_k$, $z\in\{1,4\}$. Take
$$v=1-9^nz,\qquad \lambda=9v,\qquad u=I/(9v).$$
Since $I/9$ is an integer prime to three in all cases where this choice is used, $u$ is a 3-adic unit congruent to one. The numbers $1\pm\lambda$ are also units. Hence $Y\equiv1\pmod3$, and the factor outside the brackets is a unit. Although $v<0$ here, the characteristic identity is polynomial and can be evaluated at this negative rational $Y$. All arithmetic takes place in rationals with denominators prime to three.

Put $e_i=\min(n,b_i)$. The normalized integer factors
$$U_i=f_{b_i}/9^{e_i},\qquad V_i=9 f_{b_i-1}/9^{e_i}$$
exist. Indeed
$$U_i=9^{n-e_i}z+9^{b_i-e_i}v^{b_i}(v-(9v)^2),$$
and the analogous expression for $V_i$ has exponents $1+n-e_i$ and $b_i-e_i$. Since $v\equiv1\pmod9$, these give the exact residues
$$
(U_i,V_i)\equiv
\begin{cases}
(1,1),&i<k,\\
(z+1,1),&i=k,\\
(z,0),&i>k.
\end{cases}\pmod9.
$$
Writing $S=\prod_i U_i$ and $T=\sum_i V_i\prod_{j\ne i}U_j$ gives
$$
S\equiv(z+1)z^{d-k},\qquad
T\equiv((k-1)(z+1)+1)z^{d-k}\pmod9.
$$

### Case 1. $3\mid d+2$, $9\nmid d+2$

Take $D=2(d+2)$. Then $I=9t^2$, $C=2(d^2+4)\equiv1\pmod3$, where $t=(d+2)/3$ is a unit. Thus $\rho$ is a 3-adic unit. The brackets in the closed form for $P$ equal
$$
9^{\sum e_i-1}\rho\left(\frac9\rho S-T\right).
$$
Choose $k=2$, $z=1$. Since $9/\rho\equiv0\pmod9$, the normalized expression is $-T\equiv-3\equiv6\pmod9$. Its valuation is exactly one. The outside multiplier is a unit, and $9^{\sum e_i-1}$ has even valuation. This contradiction works for every distinct set of arms of length at least two.

### Case 2. $3\nmid d+2$

Take $D=6(d+2)$. Then $I=9(d+2)^2$, $C=18(d^2+4)$, and $\rho=9\kappa$ with $\kappa$ a unit. The brackets now equal
$$
9^{\sum e_i}\kappa(\kappa^{-1}S-T).
$$
Since $v\equiv1\pmod9$ and $\lambda\equiv0\pmod9$, the value of $\kappa=u^{-1}C/(9(1+\lambda))$ modulo nine is independent of $z$. Put $c\equiv\kappa^{-1}\pmod9$. Modulo three, $\kappa\equiv2(d^2+4)$, so $c\equiv2$ if $d\equiv0$ and $c\equiv1$ if $d\equiv2$. (The class $d\equiv1$ is excluded by the premise.)

Choose $k=1$ in the first case and $k=3$ in the second case. Both give $c-(k-1)\equiv2\pmod3$. The normalized residue is
$$
(c S-T)\equiv z^{d-k}\left[(c-(k-1))(z+1)-1\right].
$$
For any residue $a\equiv2\pmod3$, either $z=1$ or $z=4$ makes $a(z+1)-1$ equal to 3 or 6 modulo nine. Indeed the three possibilities for $a$ modulo nine are 2,5,8, giving the successful choices 1,4,1 respectively. Since $z$ is a unit, $cS-T$ has valuation exactly one. Again $P(Y)$ has odd valuation, impossible.

### Case 3. $9\mid d+2$

Use $D=2(d+2)$. Then $C\equiv1$ and $I\equiv L\equiv0\pmod3$. The center star survives, giving the simple root $1$ of $P$ modulo three by the earlier CenterDegree proof.

Together the three cases exclude every spider without a direct leaf. They work for every parity of the arm lengths. Equal positive arm lengths at least two use the earlier twin-path theorem.

## Formal verification boundary

Lift.lean formalizes two parts.

- Lift.evaluation shows that an integral norm polynomial cannot have a rational evaluation $Y=A/B$, $A\equiv B\equiv1\pmod3$, satisfying $J P(Y)=9^h R$ for integers $J,R$ with $J$ prime to three and $R\equiv3$ or 6 modulo nine. This is an exact rational equality checked using Lean.
- Lift.first, Lift.second and Lift.third formalize the normalized finite product and sum, the residues of $U_i,V_i$ for arms before, at and after the chosen length, and the successful choice of $z$. The argument is parameterized by the list of distinct $b_i$. The hypothesis Lift.layer records the rational-evaluation identity after multiplying by an integer denominator $J$ prime to three. It asserts that the numerator's residue is a fixed unit multiple of $cS-T$, with the unit and $c$ independent of $z$.

The displayed path recurrence, closed form and specialization of the graph into Lift.layer are written proofs. In either case write $P(Y)=9^h F(c' S-T)$ with rational units $F$ and rational $c'$ having denominators prime to three. First choose an integer $J_0$ prime to three clearing the denominators of both $F$ and $Fc'$. Then choose an integer $t_0$ inverse to $J_0 F$ modulo nine. With $J=t_0 J_0$, the integer $R=JF(c'S-T)$ has residue $cS-T$, where $c$ is the residue of $c'$ modulo nine, independent of $z$. This realizes Lift.layer with fixed unit multiplier one. For the second arm case, $c'=9/\rho$ has residue zero. The graph-level theorem Lift.irrational assumes acyclicity, a Hermitian matrix, a single edge with integral squared weight at the positive scale, a monic integral $P$ with nonzero constant term, the characteristic identity and Lift.reduction. Lift.reduction is the pure-star identity or one of the three normalized cases. 

Reproduce with the earlier built modules on the Lean search path.

    lean +leanprover/lean4:v4.35.0 --trust=0 -j2 -DwarningAsError=true -o Lift.olean Lift.lean
    leanchecker +leanprover/lean4:v4.35.0 Lift

The independent checker constructs the trees and derives all edge weights from the vertex degrees. For degrees 3 through 8 with $9\nmid d+2$, it uses increasing lengths with initial value two or three and step one or two. It retains cases with $h\le34$, where the modulus $9^{h+1}$ fits in an unsigned 128-bit integer. It computes $v^mP(Y)$ directly by the signed matching expansion modulo that modulus, verifying divisibility by $9^h$ and a residue of 3 or 6 after division for at least one $z$. The denominator $v$ is a unit, so this is the same valuation as for $P(Y)$.

    rustc --edition 2021 -D warnings -O -C overflow-checks=yes GraphLift.rs -o graph-lift
    ./graph-lift

Observed output

    Exact valuation checks by pivot position: [8, 4, 7]; mixed parity: 10

The general tree question remains open. [Original problem](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-369710/mathdb-369710-solution.tex#L201-L202) · [Weight definition](https://arxiv.org/pdf/2508.06531v1#page=2) · [Earlier twin-path theorem](https://github.com/ElonSG/trureturing/blob/ff7e7726b75f71035abe8cd666840ea70da9e029/docs/research/dso-trees/TwinArms.lean#L174-L191)

The [forest norm theorem](https://github.com/ElonSG/trureturing/blob/a490021f517c064c2509f870c9a55d54960fe70b/docs/research/dso-trees/spider-norm/SpiderProof.md#L9-L26) and [center-degree result](https://github.com/ElonSG/trureturing/blob/a490021f517c064c2509f870c9a55d54960fe70b/docs/research/dso-trees/star-reductions/CenterDegree.md) supply the two earlier obstructions. The latter gives a simple root for the last case. The new evaluation argument covers all distinct arm lengths with no direct leaf, including mixed parity. All research additions in this directory are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Codex research agents developed and checked the proof and computation.
