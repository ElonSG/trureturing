# A connected 135-vertex graph of diminished Sombor energy 130

This proof uses F. Movahedi's [matrix definition](https://arxiv.org/pdf/2508.06531v1#page=2)
and addresses the restriction to graphs with edges discussed in #13380.
The [earlier 77-vertex solution by Principia Math In Progress](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-369710/mathdb-369710-solution.tex)
has energy 72. Here is a different example with rational spectrum.

There are six disjoint sets of ten hubs. Join the ten hubs of each set to
nine private vertices and to the same 21 shared vertices. There are no
other edges. The degrees of hubs, private vertices and shared vertices are
30, 10 and 60. The corresponding nonzero weights from a hub are
$\sqrt{10}/4$ and $\sqrt5/3$.

For the hub-by-neighbour block $B$ the Gram matrix has a constant term
$35/3$ in each entry and an extra $45/8$ within each group. Its eigenvalues
are $3025/4$ on constants, $225/4$ on group constants of total sum zero
and zero on vectors summing to zero inside each group. These spaces have
dimensions 1, 5 and 54. For each positive eigenvalue $s^2$ and eigenvector
$x$, the vectors $(x,\pm B^\top x/s)$ give the two signs of $s$.
The energy is therefore $2(55/2+5\cdot 15/2)=130$.

## Machine verification

The Lean modules import the frozen graph definition directly. The graph
construction, degrees, connectivity and matrix entries are checked in
Graph135 and Connected135 with the block defined in B135. Moments derives
a polynomial identity and the traces of the second and fourth powers.
For each possible eigenvalue x the identity gives
$28875|x|=4075x^2-4x^4$. Taking the trace therefore computes the energy
without assuming any singular values or multiplicities. Counterexample
proves the energy and existence statement. Spectrum135 bounds the spectral
support by zero and the four signed half-integers. The exact multiplicities
by sign follow by the written argument.

Use the pinned project's Mathlib environment with this directory first on
LEAN_PATH. Supply the original D5 source from the pinned revision at its
original module path and compile it first. Then run the following here.

```sh
set -eu
for mod in B135 Graph135 Connected135 Moments Counterexample Spectrum135
do
  lean --trust=0 -DwarningAsError=true -j2 -o "$mod.olean" "$mod.lean"
done
leanchecker -v D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation B135 Graph135 Connected135 Moments Counterexample Spectrum135
```

The strict builds and independent replay passed on Lean 4.35.0.
The axiom reports list only propext, Classical.choice and Quot.sound.

[Pinned source and toolchain](https://github.com/the-omega-institute/trureturing/blob/803357445a071f29150513487bfc470b5047451f/D5/S3/Combinatorics/Graph/DiminishedSomborEnergyRefutation.lean).
The file has Git blob eb57f313240424f0305377667653876c61675037. Use the same revision's
lake-manifest.json. Codex designed the graph, built the Lean proof,
independently recalculated the spectrum in a parallel source check and
ran kernel replay. The original contributions in this directory are
licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
