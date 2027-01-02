# Local obstructions for tree energy

[DominantStar](DominantStar.md) gives a criterion for arbitrary trees. In particular, the two adjacent centers of degrees five and three with all other neighbors leaves satisfy it. [CenterDegree](CenterDegree.md) and [Mixed](Mixed.md) specialize the criterion and give additional tests for spiders. [NoDirectLeaves](NoDirectLeaves.md) proves the four-arm case with lengths at least two using the unreduced characteristic polynomial, including the passage from its parity to a reduced integral polynomial.

The graph matching identities are proved in the notes. The Lean files formalize the algebraic deductions and identify their graph hypotheses. The two Rust checks use the actual degree pairs. The calculations are examples of the identities and do not limit the proofs to the tested sizes.

With the earlier SpiderNorm module and its dependencies on LEAN_PATH, add this directory to the same path. Use the following commands.

    for part in DominantStar ModThree ArmReduction Reduction Mixed CenterDegree; do
      lean +leanprover/lean4:v4.35.0 --trust=0 -j2 -DwarningAsError=true -o "$part.olean" "$part.lean" || exit 1
      leanchecker +leanprover/lean4:v4.35.0 "$part" || exit 1
    done

Original contributions in this directory are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
