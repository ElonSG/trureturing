# A graph with distinct open neighbourhoods and energy 720

**Task 5 has an affirmative answer.** There is a connected simple graph on
246 vertices with an edge, no two identical open neighbourhoods, and
diminished Sombor energy exactly 720. The proof is constructive.
[Final theorem](TwinFree720.lean#L10-L18) · [Graph](Task5Graph.lean) ·
[Connectivity and injectivity](Task5Degree.lean)

This answers [Task 5 in the follow-up questions for MathDB 369710](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-369710/mathdb-369710-solution.tex#L205-L207).
Principia Math In Progress gave a 77-vertex graph of energy 72 in the same note.
The [matrix definition](https://github.com/the-omega-institute/trureturing/blob/803357445a071f29150513487bfc470b5047451f/D5/S3/Combinatorics/Graph/DiminishedSomborEnergyRefutation.lean)
comes from F. Movahedi, [arXiv:2508.06531v1](https://arxiv.org/pdf/2508.06531v1#page=2).
The earlier example and the odd-energy example have repeated open
neighbourhoods. This construction addresses that extra condition. There
is no assertion of minimum size or of priority over independent work.

## Construction

Take all 128 seven-bit vectors as points. A mask is a linear functional
over the binary field, evaluated by the parity of the bitwise intersection.
Use 32 subspaces of masks. For each subspace take all fibres of the
simultaneous evaluation map on its basis. Each fibre is a new vertex
adjacent to exactly the points in it.

* Use the span of masks 1, 2 and 4. This gives eight blocks of size 16.
* For each of the seven nonzero masks in that span use its line.
  This gives fourteen blocks of size 64.
* For each $v$ in $\{8,32,40\}$ and each $c$ from 0 to 7, take the plane with
  basis $v+c,2v+T(c)$. Here $T$ is multiplication by the residue class of
  $X$ modulo $X^3+X+1$, encoding coefficients in increasing bit order.
  These 24 planes give 96 blocks of size 32.

Each point has degree 32, so the graph has 4096 edges. The lines give
a common block to each pair of points. Each block is nonempty. The
chosen masks span the dual, separating any two points. Each block
determines its direction by taking differences, so distinct subspaces
cannot give coincident blocks. The two sides have disjoint nonempty
neighbourhoods.

## A check of the energy

Multiply the full symmetric matrix by 3 and write $B$ for the upper
right block of this scaled matrix. For one of the 32 subspaces $S$ the
squared entry weight is 5 for a block of size 16 or 64, and $9/2$ for
a block of size 32. The binary characters $(-1)^{a\cdot x}$ form an
orthogonal basis on the points. Summing a character over the block
containing $x$ returns the block size times its value at $x$ if
$a\in S$, and zero otherwise. This diagonalizes $BB^\top$.

The planes meet the first span only at zero. Their projections onto
the last four bits are the two coordinate planes and the diagonal plane.
For a fixed projection the difference of two distinct field multipliers
is invertible. Thus distinct planes intersect only at zero.

| Character | Count | Squared singular value of $B$ |
| --- | ---: | ---: |
| Zero | 1 | $5(16+7\cdot64)+24\cdot32\cdot9/2=76^2$ |
| Nonzero in the first span | 7 | $5(16+64)=20^2$ |
| Nonzero in one of the planes | 72 | $32\cdot9/2=12^2$ |
| Other | 48 | 0 |

Each positive singular value gives two eigenvalues of opposite signs.
Undoing the scale gives energy $2(76+7\cdot20+72\cdot12)/3=720$.

## Formal verification

The Lean proof uses the graph dossier's energy definition directly.
It counts intersections instead of assuming the spectral table.
[Incidence5](Incidence5.lean) identifies the Gram matrix.
[CountD5](CountD5.lean) checks an exact convolution on 128 binary
vectors, using translation to reduce all pairs to one row.
[Moments5](Moments5.lean) derives an annihilating polynomial and the
second, fourth and sixth traces. [Spectral5](Spectral5.lean) interpolates
the absolute value on the resulting support, including zero.
[FinalCore5](FinalCore5.lean) transfers the trace argument through
reindexing and scaling. No numeric eigensolver is part of the proof.

Use Lean 4.35.0 with the linked dossier revision and its pinned Mathlib.
Build that original module, put its module root and dependency libraries
on LEAN_PATH and run `sh replay.sh` here. The final axiom reports use only
propext, Classical.choice and Quot.sound. The script compiles the twelve
source modules at trust level zero and runs leanchecker on them.

Codex contributors found the parameter set and affine family, formalized
the incidence and simple graph properties, and separately recomputed the
character spectrum by exact arithmetic. The coordinator proved the
convolution and spectral identities, linked them to the original energy
and checked the combined conclusion. Original contributions are licensed
under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
