# A counterexample to embedded saturation

[Richard Stanley](https://mathoverflow.net/questions/212368) asks in the
last paragraph of revision 3 (June 21, 2017, revision ID 568C4857-AF30-4B7E-827A-9EA767F817D6)
whether the unscaled module can always be realized inside a **prescribed**
inclusion over a discrete valuation ring with finite residue field.
The answer is **no**. The same obstruction works for every scale at least two.

## The obstruction

Write $Q_j=R/(\pi^j)$ for a discrete valuation ring with uniformizer $\pi$.
Take the partitions $\lambda=(2,1)$, $\mu=(1)$, $\nu=(1,1)$ and fix $n\ge2$.
Use

$$
M=Q_{2n}\oplus Q_n,\qquad N=\pi^n Q_{2n}\oplus 0.
$$

Multiplication by $\pi^n$ identifies $Q_n$ with $N$ by cancellation in the
domain. Reducing the first coordinate modulo $\pi^n$ and retaining the
second gives a surjection $f:M\to Q_n\oplus Q_n$ with kernel $N$.
Thus $M$, $N$ and $M/N$ have the three required scaled types.

Suppose $L$ has type $(2,1)$ and $L/(L\cap N)$ has type $(1,1)$.
Every element of $L$ is killed by $\pi^2$, hence by $\pi^n$.
Its first coordinate is therefore a multiple of $\pi^n$ in $Q_{2n}$,
so the first coordinate of $f(L)$ is zero. Since $\pi$ kills
$L/(L\cap N)$, the second coordinate of $f(L)$ is a multiple of
$\pi^{n-1}$ in $Q_n$. Thus $f(L)$ lies in a single residue-field line.
But $f(L)\cong L/(L\cap N)$ would have dimension two over that field.
This contradiction does not need the proposed type of $L\cap N$.

At scale two over the 2-adic integers the ambient group is
$\mathbb Z/16\oplus\mathbb Z/4$ with $N=4(\mathbb Z/16)\oplus0$.
A candidate would have a quotient of size four in a line of size two.
The unrestricted existence of an inclusion of the smaller types is
consistent with this obstruction. The classical saturation theorem
does not prescribe the original embedding.

## Lean evidence

[Target.lean](Target.lean) independently encodes the statement using linear
equivalences with the product of the cyclic layers, including the finite
residue field and the intersection viewed as a submodule of $L$.
[Solution.lean](Solution.lean) proves the exact negation. It establishes the
general projection argument, checks the 2-adic witness, then identifies the
one- and two-part products. The axiom report has only propext, Classical.choice
and Quot.sound. Strict checking and kernel replay passed.

Use Lean 4.35.0 with Mathlib and its dependencies on LEAN_PATH, adding the
current directory first. Run these commands in this folder.

```sh
set -eu
export LEAN_PATH="$PWD:$LEAN_PATH"
for mod in Target Solution
do
  lean --trust=0 -DwarningAsError=true -j2 -o "$mod.olean" "$mod.lean"
done
lean --trust=0 -DwarningAsError=true AuditExact.lean
leanchecker -v Target Solution
```

[Pinned project context](https://github.com/the-omega-institute/trureturing/tree/9a18534e7cd29033dbf5817d39cbaa35337cf24f).
Mathlib revision 56a005855ea17e0b0958f73ec801ae140b0a1679.
The source question is credited to Richard Stanley under its
[CC BY-SA 3.0](https://creativecommons.org/licenses/by-sa/3.0/) notice.
The explanation and Lean solution are independent contributions under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
