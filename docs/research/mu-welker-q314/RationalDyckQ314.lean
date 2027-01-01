import RationalDyckHTriangle
import RationalDyckRho

namespace RationalDyckQ314

open Finset Polynomial RationalDyckMaxExtension RationalDyckWordBridge RationalDyckFTriangle
  RationalDyckRestriction RationalDyckIntervals RationalDyckHTriangle RationalDyckRho

/-- The local peak statistic on a source word. -/
noncomputable def rhoWord {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (w : RawRationalWord a b n) : ℕ :=
  rho a b 0 (source_words_have_peaks ha hb hn w).choose.val

theorem rhoWord_eq_restriction_card {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (w : RawRationalWord a b n) (hw : RawMaximal w) :
    rhoWord ha hb hn w = (restrictionSet w).card := by
  let p := (source_words_have_peaks ha hb hn w).choose
  have heq : rawFromPeaks p = w := Subtype.ext (source_words_have_peaks ha hb hn w).choose_spec
  rw [← heq] at hw
  change rho a b 0 p.val = _
  rw [← heq, restrictionSet_eq_marks ha hb hn p (peak_facet_of_raw_maximal hw)]
  apply rho_eq_marks_card

/-- The source's f-row is the polynomial with coefficients f_{ij} and exponents i-j. -/
theorem fRow_eq_sum_fTriangle {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (i : ℕ) :
    fRow a b n i = ∑ j ∈ Finset.range (i + 1), C (fTriangle a b n i j : ℤ) * X ^ (i - j) := by
  classical
  have hle (S : Face) (hS : S ∈ rowFaces a b n i) : S.card ≤ i := by
    obtain ⟨G, _, hsub, hcard⟩ := ((rowFaces_spec ha hb hn i S).mp hS).2.1
    exact hcard ▸ Finset.card_le_card hsub
  have hm : ∀ S ∈ rowFaces a b n i, S.card ∈ Finset.range (i + 1) := by
    intro S hS
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hle S hS))
  rw [fRow, ← Finset.sum_fiberwise_of_maps_to' hm (fun j => (X : ℤ[X]) ^ (i - j))]
  apply Finset.sum_congr rfl
  intro j _
  let L := (rowFaces a b n i).filter fun S => S.card = j
  have hL : (L : Set Face) = {S | IsFace a b n S ∧ Row a b n S i ∧ S.card = j} := by
    ext S
    simp [L, rowFaces_spec ha hb hn, and_assoc]
  rw [fTriangle, ← hL, Set.ncard_coe_finset]
  simp [L, nsmul_eq_mul]

/-- The h-triangle defined by the paper's y ↦ y-1 substitution counts facets by the local statistic. -/
theorem hTriangle_eq_card_rho {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (i j : ℕ) :
    hTriangle a b n i j =
      ({w : RawRationalWord a b n |
        RawMaximal w ∧ (rawValleys (0, 0) w.val).length = i ∧ rhoWord ha hb hn w = j}.ncard : ℤ) := by
  rw [hTriangle_eq_card_restriction ha hb hn]
  congr 2
  ext w
  constructor
  · rintro ⟨hw, hi, hj⟩
    exact ⟨hw, (valley_count_is_card ha hb hn w).trans hi,
      (rhoWord_eq_restriction_card ha hb hn w hw).trans hj⟩
  · rintro ⟨hw, hi, hj⟩
    exact ⟨hw, (valley_count_is_card ha hb hn w).symm.trans hi,
      (rhoWord_eq_restriction_card ha hb hn w hw).symm.trans hj⟩

/-- Both formulas of Question 3.14 for arbitrary positive weights and length multiplier. -/
theorem question_3_14 {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (i j : ℕ) :
    (fTriangle a b n i j =
      {w : RawRationalWord a b n |
        mu ha hb hn w = i ∧ (rawValleys (0, 0) w.val).length = j}.ncard) ∧
    (hTriangle a b n i j =
      ({w : RawRationalWord a b n |
        RawMaximal w ∧ (rawValleys (0, 0) w.val).length = i ∧ rhoWord ha hb hn w = j}.ncard : ℤ)) :=
  ⟨fTriangle_eq_card ha hb hn i j, hTriangle_eq_card_rho ha hb hn i j⟩

end RationalDyckQ314

#print axioms RationalDyckQ314.fRow_eq_sum_fTriangle
#print axioms RationalDyckQ314.hTriangle_eq_card_rho
#print axioms RationalDyckQ314.question_3_14
