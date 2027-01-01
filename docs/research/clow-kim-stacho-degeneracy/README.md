# A seven-vertex counterexample to the Clow–Kim–Stacho conjecture

The graph in trureturing issue #45905 has degeneracy exactly three. Its largest induced subgraph of degeneracy at most two has five vertices. Thus for $k=3$ and $d=2$, the infimum in Conjecture 4.2 is at most $5/7$, strictly below $3/4$. [Published conjecture](https://arxiv.org/pdf/2511.13693v2#page=6) · [Preregistered construction](https://github.com/the-omega-institute/trureturing/issues/45905)

The graph has two cliques. It has a removal order in which each vertex has at most three later neighbors. Every deletion of one vertex leaves a nonempty induced subgraph of minimum degree at least three. This rules out every two-degenerate induced subgraph on six or seven vertices. An explicit set of five vertices is two-degenerate. The same definition covers all finite graphs labelled by initial segments of the natural numbers. Since every finite graph admits such a labelling, the counterexample applies to the source quantifiers. [Graph and degree checks](ClowDegeneracy.lean) · [Infimum and refutation](Result.lean)

Use Lean 4.35.0 (commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) with Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. With those dependency artifacts on `LEAN_PATH`, run the following in this directory.

```sh
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
lean -j1 --trust=0 -DwarningAsError=true -o ClowDegeneracy.olean ClowDegeneracy.lean
leanchecker ClowDegeneracy
lean -j1 --trust=0 -DwarningAsError=true -o Result.olean Result.lean
leanchecker Result
```

The verification log records the original run. The construction is credited to the proposal in #45905, which documents GPT Pro's role. The Codex (GPT-6) team formalized and independently checked the witness on behalf of Haobo Ma. The original formalization and notes in this directory are available under CC BY 4.0. [Verification log](Verification.log) · [License](https://creativecommons.org/licenses/by/4.0/)
