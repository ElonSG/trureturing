# Irrational diminished Sombor energy for all spiders

For a finite tree with at least one edge and at most one vertex of degree greater than two, the diminished Sombor energy is irrational. Here each edge with endpoint degrees a and b has weight √(a²+b²)/(a+b), and energy is the sum of the absolute eigenvalues of the weighted adjacency matrix. This addresses a family in [Task 3](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-369710/mathdb-369710-solution.tex#L201-L202).

With no branching vertex the tree is a [path](../README.md). Otherwise the unique branching vertex has degree d ≥ 3. Removing it leaves d paths, each attached by one edge at an endpoint. Count arm lengths from the branching vertex, and let b denote the number of lengths at least two.

- If b = 0, the tree is a star. Its only nonzero eigenvalues are ±√(d(d²+1))/(d+1). A rational energy would make d(d²+1) a square. The factors are coprime, so d²+1 would be a square, although it lies strictly between d² and (d+1)².
- If b = 1, use the [one-arm proof](../one-long-arm/OneLong.md).
- If b = 2 and the longer arms have equal lengths, use [the two equal pendant paths theorem](../TwoPendants.md). If they have distinct lengths, use [the two-arm proof](TwoLong.md), which allows all d−2 direct leaves.
- If b ≥ 3, use [the mixed-arm proof](../three-long-arms/MixedLift.md) together with the [no-direct-leaves case](../all-long-arms/Lift.md) and [the equal-arm theorem](../TwoPendants.md).

The proof uses the [forest norm identity](../spider-norm/SpiderProof.md). The graph reductions and local field arguments are written proofs. The accompanying Lean files certify specific steps as described in each note. The final case includes [arithmetic certificates](TwoLong.lean) and independent checks of [weighted graphs](CheckTwoLong.rs), [ternary reductions](CheckCritical.rs) and [prime conditions](CheckPrimes.rs). Trees having two or more branching vertices remain outside this theorem.

Codex research agents developed and independently checked these results. The original contributions in this directory are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
