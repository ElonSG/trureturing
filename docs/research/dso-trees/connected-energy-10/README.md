# The least order with positive integer diminished Sombor energy is ten

[Task 2](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-369710/mathdb-369710-solution.tex#L199-L200) asks for the least order of a connected simple
graph with positive integer diminished Sombor energy. The minimum
is **10**. The witness has energy exactly 10. Exact computation
establishes the lower bound.

## Ten vertices suffice

Start with an eight-cycle alternating between four left and four
right vertices. Add one vertex on each side, adjacent to all vertices
on the opposite side. The graph is connected and has seventeen edges.
The old vertices have degree three and the new ones degree five.
The edge weight is $\sqrt{d_u^2+d_v^2}/(d_u+d_v)$, which equals
$1/\sqrt2$ on equal-degree edges and $\sqrt{34}/8$ on the others.

Write $B$ for the weighted block from left to right. Order the
old vertices so the upper-left unweighted block is
$$
C=\begin{pmatrix}1&1&0&0\\1&0&0&1\\0&0&1&1\\0&1&1&0\end{pmatrix}.
$$
Then $B$ is symmetric. Scale it by $4\sqrt2$ to obtain $D$.
The three-dimensional subspace supported on the old coordinates
with zero coordinate sum is invariant under $D$. On it the squared
eigenvalues are $32,32,0$, since $C^2$ is circulant with first row
$(2,1,0,1)$. The orthonormal basis of constants and the last vertex
on the complementary subspace gives the block
$$
\begin{pmatrix}8&2\sqrt{17}\\2\sqrt{17}&4\end{pmatrix}.
$$
Its eigenvalues are $6+6\sqrt2$ and $6-6\sqrt2$. Thus the singular
values of $D$ sum to $20\sqrt2$. The full matrix has a pair of
eigenvalues of opposite signs for each nonzero singular value of $B$.
Its energy is $2(20\sqrt2)/(4\sqrt2)=10$.

## The lower bound

The one-vertex graph has zero energy. Two [exact enumerations](https://github.com/ElonSG/trureturing/tree/d53de133f2c7654b1e940502a1f2aef328970b1a/docs/research/dso-trees/integer-energy-lower-bound)
cover the connected simple graphs at each order from two to nine, up to
isomorphism. Each covers 261,080 classes at order nine. They test the
signed-sum polynomial modulo suitable primes. Both exclude every
positive integer candidate, using the exact spectrum of the eight-cycle
where needed. The lower-bound argument and reproduction commands are in
the linked package. The minimum-order conclusion uses that computation.

## Verification

The [original matrix](https://github.com/the-omega-institute/trureturing/blob/803357445a071f29150513487bfc470b5047451f/D5/S3/Combinatorics/Graph/DiminishedSomborEnergyRefutation.lean) is the TrureTuring formalization of
Movahedi's definition. [TenGraph](TenGraph.lean) verifies connectivity,
degrees and all weighted entries. [TenEnergy](TenEnergy.lean) checks
an annihilating relation and the second, fourth and sixth traces of
the scaled matrix. Interpolation on the spectral support gives its
energy. [The final theorem](TenEnergy.lean#L243-L248) proves the
10-vertex witness against the original definition.

[CheckTen](CheckTen.rs) independently constructs all edges and computes
the characteristic polynomial of $32 BB^\top$ in $\mathbb Z[\sqrt{17}]$.
The polynomial is $t(t-32)^2(t^2-216t+1296)$.

Use Lean 4.35.0 with the original dossier and pinned Mathlib on
LEAN_PATH. Include the current directory and run:

~~~sh
set -eu
export LEAN_PATH="$PWD:$LEAN_PATH"
for mod in TenGraph TenEnergy
do
  lean +leanprover/lean4:v4.35.0 -t0 -j2 -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done
leanchecker +leanprover/lean4:v4.35.0 -v TenGraph TenEnergy
rustc --edition=2021 -O -Dwarnings -C overflow-checks=yes CheckTen.rs -o check-ten
./check-ten
~~~

The graph contributor found the witness and formalized its graph and
edge weights. The coordinator adapted the earlier trace argument and
replayed both Lean modules. A separate contributor checked the graph
and spectrum by exact determinant expansion and reran both lower-bound
enumerations. The lower-bound contributor devised the two exact
searches. Principia Math In Progress posed the follow-up questions,
using the energy defined by F. Movahedi.
Original contributions under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
