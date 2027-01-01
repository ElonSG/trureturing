# Strict log-concavity of the positive Lah rows

This is a Lean verification accompanying trureturing issue #9409. It
credits the weighted path exchange to Umesh Shankar. His Corollary 17
states log-concavity. The comparison in the proof of Theorem 3 is
strict for the Lah stay weight and constant advance weight.

`TankosicSource.conjecture9` proves the strict inequality at every positive
entry of the array from Tankosič's Theorem 4 with its original seed and zero
extension, including both edges of the positive support. The two
`shankar_*` examples check the printed coordinate mismatch in Shankar's
Eq. (5). With the seed at the shifted origin (0,0), the coefficient has
offset 2r−1. With the shifted origin (1,1), the printed offset is correct.

In a Lean 4.35.0 environment with Mathlib pinned to
`56a005855ea17e0b0958f73ec801ae140b0a1679`, put this directory on
`LEAN_PATH`. Compile the modules in order with `lean --trust=0
-DwarningAsError=true -o MODULE.olean MODULE.lean` and replay each with
`leanchecker MODULE`.

1. `TankosicWeight`
2. `TankosicPaths`
3. `TankosicCounts`
4. `TankosicSource`

All four modules passed both commands. The formalization was prepared
and checked using Codex. This contribution is licensed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

- A. Ž. Tankosič, *The (l,r)-Lah Numbers*, J. Integer Seq. 26 (2023),
  23.2.6, Definition 2, Theorem 4 and Conjecture 9.
  [Published PDF](https://cs.uwaterloo.ca/journals/JIS/VOL26/Tankosic/tank2.pdf)
- U. Shankar, *A Combinatorial Method for Log-Concavity of Rows of
  Triangular Arrays*, Electron. J. Combin. 33(3) (2026), #P3.43, §3.2,
  Remark 16 and Corollary 17. [Published article](https://doi.org/10.37236/15031)
