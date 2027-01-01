import Q313Cancellation
import Q313Successive
import Q313Avoidance
import RationalDyckHTriangle

namespace Q313Corollary

open Finset RationalDyckWordBridge RationalDyckRestriction
  RationalDyckIntervals RationalDyckFTriangle RationalDyckHTriangle
  Q313Cancellation Q313Successive Q313Avoidance

/-- The original path class is partitioned by the earliest maximal completion. -/
theorem row_partition {n : ℕ} (hn : 0 < n) (i j : ℕ) :
    fTriangle 1 1 n i j =
      ∑ w ∈ rowFacets 1 1 n i, (level (restrictionSet w) (ValleySet w) j).card := by
  classical
  let facets := rowFacets 1 1 n i
  let pieces (w : RawRationalWord 1 1 n) := level (restrictionSet w) (ValleySet w) j
  have hdisjoint : (↑facets : Set (RawRationalWord 1 1 n)).PairwiseDisjoint pieces := by
    intro v hv w hw hne
    refine disjoint_left.mpr ?_
    intro S hvS hwS
    obtain ⟨hrv, hsv, _⟩ := mem_level.mp hvS
    obtain ⟨hrw, hsw, _⟩ := mem_level.mp hwS
    have hv' := (earliest_iff_interval (by decide : 0 < (1 : ℕ)) (by decide) hn).mpr
      ⟨((mem_rowFacets v).mp hv).1, hrv, hsv⟩
    have hw' := (earliest_iff_interval (by decide : 0 < (1 : ℕ)) (by decide) hn).mpr
      ⟨((mem_rowFacets w).mp hw).1, hrw, hsw⟩
    exact hne (earliest_unique (by decide) (by decide) hn hv' hw')
  have hrow : facets.biUnion pieces = (rowFaces 1 1 n i).filter fun S => S.card = j := by
    rw [rowFaces, filter_biUnion]
    ext S
    simp only [facets, pieces, mem_biUnion, mem_level, mem_filter, mem_interval, and_assoc]
  have hfaces : (↑(facets.biUnion pieces) : Set Face) =
      {F | IsFace 1 1 n F ∧ Row 1 1 n F i ∧ F.card = j} := by
    ext S
    rw [mem_coe, hrow, mem_filter, rowFaces_spec (by decide) (by decide) hn]
    simp only [Set.mem_ofPred_eq, and_assoc]
  rw [fTriangle, ← hfaces, Set.ncard_coe_finset, card_biUnion hdisjoint]

/-- The first count in the question, read directly from classical word statistics. -/
noncomputable def A {n : ℕ} (hn : 0 < n) (i k : ℕ) : ℕ :=
  {w : RawRationalWord 1 1 n |
    mu (by decide) (by decide) hn w = i ∧
      (rawValleys (0, 0) w.val).length = k}.ncard

/-- The second count in the question, read directly from classical word statistics. -/
noncomputable def B (n i k : ℕ) : ℕ :=
  {w : RawRationalWord 1 1 n |
    AvoidsUUDD w ∧ (rawValleys (0, 0) w.val).length = i ∧ suc w = i - k}.ncard

private theorem A_eq_triangle {n : ℕ} (hn : 0 < n) (i k : ℕ) :
    A hn i k = fTriangle 1 1 n i k :=
  (fTriangle_eq_card (by decide) (by decide) hn i k).symm

private theorem B_eq_fibre {n i k : ℕ} (hn : 0 < n) (hk : k ≤ i) :
    B n i k = ((rowFacets 1 1 n i).filter fun w => (restrictionSet w).card = k).card := by
  classical
  let L := (rowFacets 1 1 n i).filter fun w => (restrictionSet w).card = k
  have he : (↑L : Set (RawRationalWord 1 1 n)) =
      {w | AvoidsUUDD w ∧ (rawValleys (0, 0) w.val).length = i ∧ suc w = i - k} := by
    ext w
    simp only [L, mem_coe, mem_filter, mem_rowFacets, Set.mem_ofPred_eq,
      valley_count_is_card (by decide) (by decide) hn w,
      avoids_iff_maximal (by decide) (by decide) hn w]
    constructor
    · rintro ⟨⟨hm, hi⟩, hr⟩
      refine ⟨hm, hi, ?_⟩
      have := restriction_card_add_suc hn w hm
      omega
    · rintro ⟨hm, hi, hs⟩
      refine ⟨⟨hm, hi⟩, ?_⟩
      have := restriction_card_add_suc hn w hm
      omega
  rw [B, ← he, Set.ncard_coe_finset]

/-- The positive sum counts ways to omit i-j successive valleys from a maximal path. -/
theorem positive_formula {n i j : ℕ} (hn : 0 < n) (hji : j ≤ i) :
    A hn i j = ∑ k ∈ range (j + 1), (i - k).choose (i - j) * B n i k := by
  classical
  let F := rowFacets 1 1 n i
  let r (w : RawRationalWord 1 1 n) := (restrictionSet w).card
  have hr (w : RawRationalWord 1 1 n) (hw : w ∈ F) : r w ≤ i :=
    ((mem_rowFacets w).mp hw).2 ▸ card_le_card (restriction_subset w)
  calc
    _ = ∑ w ∈ F, (level (restrictionSet w) (ValleySet w) j).card := by
      rw [A_eq_triangle, row_partition hn]
    _ = ∑ w ∈ F, (i - r w).choose (i - j) := by
      apply sum_congr rfl
      intro w hw
      have hc := ((mem_rowFacets w).mp hw).2
      rw [card_level (restriction_subset w) (hc.symm ▸ hji), hc]
    _ = ∑ w ∈ F with r w ∈ range (j + 1), (i - r w).choose (i - j) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro w hw
      by_cases h : r w ∈ range (j + 1)
      · simp [h]
      · rw [ite_eq_right h]
        apply Nat.choose_eq_zero_of_lt
        have hjlt : j < r w := by simpa using h
        have := hr w hw
        omega
    _ = ∑ k ∈ range (j + 1), (i - k).choose (i - j) * B n i k := by
      rw [← sum_fiberwise_eq_sum_filter]
      apply sum_congr rfl
      intro k hk
      have hkj : k ≤ j := Nat.le_of_lt_succ (mem_range.mp hk)
      rw [B_eq_fibre hn (hkj.trans hji)]
      change _ = (i - k).choose (i - j) * (F.filter fun w => r w = k).card
      calc
        _ = ∑ _w ∈ F with r _w = k, (i - k).choose (i - j) := by
          apply sum_congr rfl
          intro w hw
          rw [(mem_filter.mp hw).2]
        _ = _ := by simp [mul_comm]

/-- The alternating sum cancels by toggling a successive valley in a fixed outer choice. -/
theorem signed_formula {n i j : ℕ} (hn : 0 < n) (hji : j ≤ i) :
    (B n i j : ℤ) = ∑ k ∈ range (j + 1),
      (-1 : ℤ) ^ (j - k) * ((i - k).choose (j - k) : ℤ) * (A hn i k : ℤ) := by
  classical
  let F := rowFacets 1 1 n i
  let r (w : RawRationalWord 1 1 n) := (restrictionSet w).card
  symm
  calc
    _ = ∑ k ∈ range (j + 1), ∑ w ∈ F,
        (-1 : ℤ) ^ (j - k) * ((i - k).choose (j - k) : ℤ) *
          ((level (restrictionSet w) (ValleySet w) k).card : ℤ) := by
      simp_rw [A_eq_triangle, row_partition hn, Nat.cast_sum, mul_sum]
      rfl
    _ = ∑ w ∈ F, ∑ k ∈ range (j + 1),
        (-1 : ℤ) ^ (j - k) * ((i - k).choose (j - k) : ℤ) *
          ((level (restrictionSet w) (ValleySet w) k).card : ℤ) := sum_comm
    _ = ∑ w ∈ F, if r w = j then (1 : ℤ) else 0 := by
      apply sum_congr rfl
      intro w hw
      have hc := ((mem_rowFacets w).mp hw).2
      simpa only [hc] using weighted_level (restriction_subset w) (hc.symm ▸ hji)
    _ = _ := by
      rw [B_eq_fibre hn hji]
      change _ = ((F.filter fun w => r w = j).card : ℤ)
      rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
      simp

/-- Corollary 3.12 in its printed order, using no h-polynomial substitution. -/
theorem corollary_3_12 {n i j : ℕ} (hn : 0 < n) (hji : j ≤ i) :
    ((B n i j : ℤ) = ∑ k ∈ range (j + 1),
      (-1 : ℤ) ^ (j - k) * ((i - k).choose (j - k) : ℤ) * (A hn i k : ℤ)) ∧
    (A hn i j = ∑ k ∈ range (j + 1), (i - k).choose (i - j) * B n i k) :=
  ⟨signed_formula hn hji, positive_formula hn hji⟩

end Q313Corollary

#print axioms Q313Corollary.row_partition
#print axioms Q313Corollary.corollary_3_12
