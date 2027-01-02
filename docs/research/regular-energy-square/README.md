# Rational squares of energy and a consequence for diminished Sombor energy

For a finite regular simple graph, if the square of the ordinary adjacency
energy is rational then the energy is an even integer. Conversely every
even integer has rational square. The implication in the graph setting is
the theorem regular_even at the end of EnergySquare.lean. The argument
allows empty graphs.

A second statement concerns diminished Sombor energy. Whenever the graph
has at least one edge and the degrees agree across each edge, the diminished
Sombor energy is not an integer. This covers a disjoint union of regular
components of different degrees with arbitrary isolated vertices. See
component_regular_case in ComponentRegular.lean. The [connected odd-energy
example](https://github.com/ElonSG/trureturing/tree/ee142eaf2f6af6144036747c6e0acdc3edbdc4f6/docs/research/odd-diminished-sombor) has different endpoint degrees.

## Why the rational square matters

Use the conjugation argument of the earlier regular graph dossier. For
a nonzero regular degree, the adjacency spectrum has a fixed positive
integer root, the degree. More generally, a positive degree layer provides
one if degrees agree across every edge. The indicator vector of that layer
is an eigenvector. Let $P$ be the sum of the positive eigenvalues. Trace zero
makes the sum of all negative eigenvalues $-P$. The ordinary energy is $2P$.

If $P^2$ is rational and $P$ is irrational, some automorphism of the splitting
field takes $P$ to $-P$. Such an automorphism permutes the roots with
multiplicity. The image of the positive roots must still contain the
positive integer root, so its sum is strictly larger than the sum of the
negative roots. This is impossible. Rational $P$ is integral because it
is a sum of algebraic integers. The zero-degree case has energy zero.

When endpoint degrees agree, all edges have diminished Sombor weight
$1/\sqrt2$. An integer diminished Sombor energy would require the ordinary
energy to equal an integer times $\sqrt2$. The same fixed-root argument
excludes this directly, including for odd multipliers.

## Sources and scope

The proof builds on [#18578 and #20320](https://github.com/the-omega-institute/trureturing/pull/20320),
whose [dossier](https://github.com/the-omega-institute/trureturing/blob/803357445a071f29150513487bfc470b5047451f/Problems/ramane-kitturmath-2023-regular-graph-energy-conjecture-3-11.md#L94-L98)
proposes the rational-square question. The positive-degree case appears in
the [second dossier](https://github.com/the-omega-institute/trureturing/blob/803357445a071f29150513487bfc470b5047451f/Problems/movahedi-2025-diminished-sombor-energy-integer.md#L145-L154).
The earlier conjugation argument provided the fixed-root idea.
The rational-square generalization, parity deduction and componentwise
application are supplied here. Codex agents produced and checked the
formalizations. No literature priority is claimed.

Use Lean 4.35.0 with the [base](https://github.com/the-omega-institute/trureturing/tree/803357445a071f29150513487bfc470b5047451f)
and its locked Mathlib. Compile the two imported D5 files at their original
module paths. With this directory on LEAN_PATH, run the following.

```sh
set -eu
for mod in EnergySquare ComponentRegular
do
  lean --trust=0 -DwarningAsError=true -j1 -o "$mod.olean" "$mod.lean"
  leanchecker -v "$mod"
done
```

The original contributions in this directory are licensed
under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
