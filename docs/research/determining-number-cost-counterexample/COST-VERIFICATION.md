# A tree counterexample to the determining-number cost bound

The tree preregistered in trureturing #45324 has 99 vertices, determining number 17, and 2-distinguishing cost 49. The proposed bound in Conjecture 4.1 is 45 for this input, since the minimum total weight of 17 distinct five-bit strings is 28. The example refutes the universal upper-bound assertion. [Conjecture 4.1, arXiv v3, p. 20](https://arxiv.org/pdf/2505.21299v3#page=20) · [Preregistration](https://github.com/the-omega-institute/trureturing/issues/45324)

## The counterexample

Start with a hub. Attach two leaves directly to it. Also attach sixteen four-vertex paths at the hub and two new leaves at the far endpoint of each path. There are 17 disjoint leaf pairs. Their independent swaps force every determining set to meet every pair. The hub is the unique vertex of degree 18. Its degree and the distance layers show that every automorphism permutes the sixteen paths while preserving the four positions on them, and transports the leaf pairs accordingly. Fixing one selected leaf from every pair fixes all paths and the other leaves. This gives determining number 17.

Each leaf pair must receive both colors, since its swap fixes all other vertices. If two four-vertex paths have the same color word, exchanging the paths and matching their leaves by color is a color-preserving automorphism. Thus every distinguishing coloring uses all sixteen four-bit words, exactly once. Each color occurs 32 times on the paths and 17 times in leaf pairs. Conversely, assigning all sixteen words to the paths and splitting all leaf pairs gives a distinguishing coloring, with color classes of sizes 49 and 50 after coloring the hub.

Among the 32 five-bit words there is one word of weight zero, five of weight one and ten of weight two. A minimum family of size 17 takes these sixteen words and one word of weight three. The total weight is 5 + 20 + 3 = 28.

## Evidence

| File | Scope |
| --- | --- |
| `CostGraph.lean` | The actual Mathlib simple graph, its degrees, connectedness and tree property, and the action of arbitrary graph automorphisms on paths and leaves. |
| `CostSymmetry.lean` | Graph automorphisms from arbitrary path permutations and independently chosen permutations of the direct and terminal leaf pairs. |
| `CostCounts.lean` | Determining sets meet all 17 leaf pairs, and a set meeting each in one chosen leaf determines the graph. Every distinguishing two-coloring splits each pair and uses distinct path words. |
| `CostResult.lean` | The exact minimum values and the literal refutation of the universal upper bound. The theorem uses the minimum size of a color class, and a minimizing family of distinct binary strings of length `Nat.clog 2 n`. |
| `CostConsumer.lean` | Independent entry point that imports the result and checks the tree, all three minimum values and the negation as explicitly typed statements. |
| `cost_replay.rs` | Independent verification of all 17 leaf swaps and 120 path transpositions against the adjacency matrix, of the explicit determining set and coloring by rooted colored-tree signatures, and of the five-bit weight minimum by exact enumeration. |

The independent replay reports 99 vertices and 98 edges, color-class sizes 49 and 50, and minimum weight 28. The Lean proof supplies the universal lower bounds over arbitrary graph automorphisms and colorings. The arithmetic computation uses the fixed finite word domains and kernel evaluation. The source problem only requires a single counterexample to its universal upper bound.

## Reproduce the checks

Use Lean 4.35.0 and a Mathlib checkout at commit `56a005855ea17e0b0958f73ec801ae140b0a1679` with its compiled dependencies. In that checkout, run `lake exe cache get` if those dependencies still need to be built or downloaded. Set `mathlib_dir` to the absolute path of that checkout, then run the following from this directory. [Mathlib revision](https://github.com/leanprover-community/mathlib4/commit/56a005855ea17e0b0958f73ec801ae140b0a1679)

```sh
(
  set -eu
  mathlib_paths=$(cd "$mathlib_dir" && lake env printenv LEAN_PATH)
  export LEAN_PATH="$PWD:$mathlib_paths"
  for module in CostGraph CostSymmetry CostCounts CostResult CostConsumer; do
    lean +leanprover/lean4:v4.35.0 --trust=0 -DwarningAsError=true \
      -o "$module.olean" "$module.lean"
    leanchecker +leanprover/lean4:v4.35.0 "$module"
  done
)
rustc --edition=2021 -O cost_replay.rs -o cost-replay
./cost-replay
```

The Lean axiom audit for `CostResult.refutation` lists `propext`, `Classical.choice` and `Quot.sound`. The Rust replay reports the following values.

```text
vertices=99 edges=98 independent_leaf_swaps=17 arm_transpositions=120
determining witness=17 color class sizes=49/50 least binary weight=28
```

## Source and literature checks

- Visually checked the defining quantifiers, ceiling, inequality and separate sharpness sentence in Conjecture 4.1 on p. 20, plus the definitions on pp. 1–2. On pp. 19–20 the paper's graphs `H_n` have a different hub structure and use uniform path lengths based on `ceil(log₂ n)`. The registered tree puts one leaf pair directly at the hub, allowing the other sixteen pairs to require all four-bit words. [Fixed source PDF](https://arxiv.org/pdf/2505.21299v3)
- Read Alikhani–Soltani on corona products, Boutin et al. on generalized Mycielskian graphs and Dobson et al. on cubic vertex-transitive graphs. Their setting and bounds differ from Conjecture 4.1 and the registered tree. The same authors' work on central and middle graphs concerns automorphism groups and distinguishing colorings after graph transformations. Banerjee's later Cayley-graph paper concerns total and edge distinguishing invariants. [Alikhani–Soltani](https://arxiv.org/pdf/1710.07527v1) · [Boutin et al.](https://arxiv.org/pdf/2007.15284v2) · [Dobson et al.](https://arxiv.org/pdf/2507.05821v1) · [Same authors](https://arxiv.org/pdf/2507.16301v3) · [Banerjee](https://arxiv.org/pdf/2611.07497v2)
- The arXiv topic queries returned 23 and 8 records. The broader author query, which also picked up other authors named Banerjee, returned 160 records and was capped at 100. The strongest mathematical matches were checked separately above. Crossref returned no matching journal edition among the top 20 title/author results. The DataCite title-and-relation search returned the source alone. Semantic Scholar and Zenodo returned HTTP 429. The project combined issue/PR searches for Gopaulsingh and the topic returned only #45324, whose timeline had a milestone event and zero comments. The public Lean4Human catalogue returned zero items for the exact arXiv ID and no continuation. The searches support the stated status within their coverage. [Issue #45324](https://github.com/the-omega-institute/trureturing/issues/45324)

## Credit and license

Alexa Gopaulsingh, Zalán Molnár and Amitayu Banerjee stated Conjecture 4.1. The 99-vertex construction comes from the issue opening posted by `ElonSG`. Codex carried out the Lean formalization, the independent replay and the source checks. [Source paper](https://arxiv.org/abs/2505.21299v3) · [Issue opening](https://github.com/the-omega-institute/trureturing/issues/45324)

The original contributions in this directory are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
