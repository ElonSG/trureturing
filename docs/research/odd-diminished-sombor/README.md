# Odd integer diminished Sombor energy

**Yes.** A connected simple bipartite graph on 296 vertices has diminished
Sombor energy **225**. The theorem `odd_integer_energy` in
[OddEnergy.lean](OddEnergy.lean) uses the original definition in the
TrureTuring graph dossier and includes a witness edge and connectivity.

This answers [Task 4 in the follow-up questions for MathDB 369710](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-369710/mathdb-369710-solution.tex#L203-L204).
Principia Math In Progress gave a 77-vertex graph of energy 72 in the same note.
F. Movahedi's [paper](https://arxiv.org/pdf/2508.06531v1#page=2) defines the
matrix and poses Conjecture 5.1 on page 19. The literal conjecture already
has a one-vertex counterexample in https://github.com/the-omega-institute/trureturing/issues/13380.
The new question asks for parity.

## How to construct the graph

Make 21 disjoint groups. Each group has four hubs and ten private vertices.
Add two shared vertices. Join each hub to every private vertex in its
own group and to both shared vertices. Add no other edges. Every vertex
is connected to a shared vertex by at most two steps. The hubs, private
vertices and shared vertices have degrees 12, 4 and 84 respectively.
There are 1,008 edges.

For degrees $p,q$ the weight of an edge is $\sqrt{p^2+q^2}/(p+q)$.
Thus a hub has ten private weights $\sqrt{10}/4$ and two shared
weights $5\sqrt{2}/8$. In hub-first order the weighted matrix has
off-diagonal blocks $B,B^T$ and diagonal blocks zero.

Every pair of hubs shares the two global neighbours. Hubs in the same
group also share ten private neighbours. Writing $J_s$ for the all-ones
matrix, we obtain

$$
BB^T = \frac{25}{4}(I_{21}\otimes J_4)+\frac{25}{16}J_{84}.
$$

The 63-dimensional space of within-group differences has eigenvalue zero.
The 20-dimensional space of group constants summing to zero has eigenvalue
25. The all-ones vector has eigenvalue $25+84\cdot25/16=625/4$.
Each eigenvector $x$ for $s^2>0$ yields the two eigenvectors
$(x,\pm B^T x/s)$ of the full matrix. Its nonzero spectrum consists of
$\pm 5$ with multiplicity 20 each and $\pm 25/2$ with multiplicity one
each. Hence the energy is $2(20\cdot5+25/2)=225$.

## Lean verification

The proof takes the graph all the way to its energy. In particular the
singular values and their multiplicities are not inputs. The two traces
are $2625/2$ and $590625/8$ for the second and fourth powers, respectively.
The annihilating polynomial in Moments296 limits every eigenvalue to
zero or one of the four signed values above. On that set
$4375|x|=975x^2-4x^4$. Summing proves the exact energy.
Spectrum296 checks the spectral support separately. The multiplicities
are explained above.

Use the pinned project's Mathlib environment with this directory first on
LEAN_PATH. Supply the original D5 source from the pinned revision at its
original module path and compile it first. Then run the following here.

```sh
set -eu
for mod in B296 Graph296 Connected296 Moments296 OddEnergy Spectrum296
do
  lean --trust=0 -DwarningAsError=true -j2 -o "$mod.olean" "$mod.lean"
done
leanchecker -v D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation B296 Graph296 Connected296 Moments296 OddEnergy Spectrum296
```

The strict builds and independent replay passed on Lean 4.35.0.
The axiom reports list only propext, Classical.choice and Quot.sound.

[Pinned source and toolchain](https://github.com/the-omega-institute/trureturing/blob/803357445a071f29150513487bfc470b5047451f/D5/S3/Combinatorics/Graph/DiminishedSomborEnergyRefutation.lean).
The file has Git blob eb57f313240424f0305377667653876c61675037. Use the same revision's
lake-manifest.json. Codex designed the graph, built the Lean proof,
independently recalculated the spectrum in a parallel source check and
ran kernel replay. The original contributions in this directory are
licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
