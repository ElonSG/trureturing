# Mu–Welker Q3.13 Lean verification

The formal target `Q313Corollary.corollary_3_12` proves the two displayed identities of Corollary 3.12 in source order. It quantifies over semilength $n\ge1$ and all $j\le i$, including the source range $i\le n-1$. Its $A$ class consists of classical $(1,1)$ Dyck words with the source peak-minimum statistic and actual adjacent-`DU` valley count. Its $B$ class uses literal contiguous `UUDD` avoidance, the same valley count and the source's successive-valley count. [Corollary 3.12 and Question 3.13](https://arxiv.org/pdf/2609.14054v1#page=13) · [Written proof](DirectCombinatorialProof.md)

## Theorem dependencies

- `Q313Avoidance.avoids_iff_maximal` proves that a word contains literal `UUDD` precisely when a peak has at least two rises and two falls, then applies the maximal-face equivalence. A `UUDD` occurrence cannot cross a `DU` junction.
- `Q313Successive.restriction_eq_nonsuccessive` proves that at slope $(1,1)$, the marks in the signed lexicographic restriction set are exactly the nonsuccessive valleys. The preceding breakpoint can be the virtual origin. A peak immediately before an interior valley is unmarked precisely when it is `UD`.
- `Q313Completion.complete_is_earliest` realizes the completion of the written proof. It replaces a peak $U^uD^d$ with $(UD)^{m-1}U^{u-m+1}D^{d-m+1}$ and proves the resulting path is the first maximal facet containing the old valleys. `Q313Completion.unique_collapse` uses the checked adjacent-peak merging construction to produce the unique word with the chosen valley set and verifies that the same completion returns the original facet.
- `Q313Cancellation.card_level` counts subsets of a fixed size by taking complements. `Q313Cancellation.signed_between` checks a toggle that preserves its domain, has no fixed points and flips the sign. `Q313Cancellation.weighted_level` groups signed pairs by their outer subset and counts the survivors.
- `Q313Corollary.row_partition` identifies a valley-count layer with a disjoint union of maximal-path intervals. The signed and positive formulas count those intervals and apply the path-count bridges. The formula proof uses no polynomial identity. Its import of `RationalDyckHTriangle` supplies the finite row and facet sets and their membership proofs.

## Fixed inputs and replay

The previously public dependencies are exactly seven modules at the linked commit. They are `RationalDyckStatistics`, `RationalDyckMaxExtension`, `RationalDyckWordBridge`, `RationalDyckFTriangle`, `RationalDyckRestriction`, `RationalDyckIntervals` and `RationalDyckHTriangle`. Their fetched contents match the preserved Q3.14 sources byte for byte. `PublicQ314.SHA256SUMS` pins the seven files and `Lean.SHA256SUMS` pins the five new modules. [Fixed public Q3.14 source tree](https://github.com/ElonSG/trureturing/tree/dd8ea37b20344f6062d64ee86ce3905c101c038b/docs/research/mu-welker-q314)

The replay pins Lean 4.35.0 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and uses Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. With the pinned build dependencies available through `LEAN_PATH`, run `sh replay-lean.sh /path/to/pinned-q314-sources`. The script validates the hashes, strictly compiles twelve modules in a fresh directory and runs `leanchecker` on `Q313Completion` and `Q313Corollary`, covering both dependency closures. The final declarations use the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`. [Fresh replay log](LeanVerification.log)


Mu and Welker posed Question 3.13. The Codex (GPT-6) team developed the proof and Lean verification on behalf of Haobo Ma. The original contributions in this directory are available under CC BY 4.0. [License](https://creativecommons.org/licenses/by/4.0/)
