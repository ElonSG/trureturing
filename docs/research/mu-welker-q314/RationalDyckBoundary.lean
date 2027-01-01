import RationalDyckHTriangle
import RationalDyckRho

namespace RationalDyckBoundary

open Finset Polynomial RationalDyckWordBridge RationalDyckFTriangle RationalDyckRestriction
  RationalDyckIntervals RationalDyckHTriangle RationalDyckRho

private theorem ceil_le_iff_weight {a b h : ℤ} (ha : 0 < a) (s : ℤ) :
    ⌈((b : ℚ) - h) / a⌉ ≤ s ↔ b ≤ h + a * s := by
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  rw [Int.ceil_le, div_le_iff₀ ha']
  norm_cast
  rw [mul_comm s a]
  omega

theorem threshold_exists {a b h : ℤ} (ha : 0 < a) :
    ∃ s : ℕ, 0 < s ∧ b ≤ h + a * s := by
  let z : ℤ := max 1 ⌈((b : ℚ) - h) / a⌉
  have hz : 1 ≤ z := le_max_left _ _
  have hceil : ⌈((b : ℚ) - h) / a⌉ ≤ z := le_max_right _ _
  have hcast : (z.toNat : ℤ) = z := Int.toNat_of_nonneg (by omega)
  exact ⟨z.toNat, by omega, hcast.symm ▸ (ceil_le_iff_weight ha z).mp hceil⟩

/-- The least positive rise count in the local statistic equals the ceiling formula. -/
theorem threshold_eq_max_ceil {a b h : ℤ} (ha : 0 < a)
    (hex : ∃ s : ℕ, 0 < s ∧ b ≤ h + a * s) :
    (threshold a b h hex : ℤ) = max 1 ⌈((b : ℚ) - h) / a⌉ := by
  classical
  let z : ℤ := max 1 ⌈((b : ℚ) - h) / a⌉
  have hz : 1 ≤ z := le_max_left _ _
  have hceil : ⌈((b : ℚ) - h) / a⌉ ≤ z := le_max_right _ _
  have hcast : (z.toNat : ℤ) = z := Int.toNat_of_nonneg (by omega)
  change (Nat.find hex : ℤ) = z
  refine le_antisymm ?_ ?_
  · have hzspec : 0 < z.toNat ∧ b ≤ h + a * z.toNat :=
      ⟨by omega, hcast.symm ▸ (ceil_le_iff_weight ha z).mp hceil⟩
    have hmin := Nat.find_min' hex hzspec
    omega
  · have hs := Nat.find_spec hex
    exact max_le (by omega) ((ceil_le_iff_weight ha _).mpr hs.2)

/-- The empty word satisfies the defining weighted prefix and balance conditions. -/
def emptyWord (a b : ℕ) : RawRationalWord a b 0 :=
  ⟨[], by simp, by simp, by simp [RawLegal, rawHeight, RationalDyckStatistics.height]⟩

theorem zero_word {a b : ℕ} (w : RawRationalWord a b 0) : w = emptyWord a b := by
  apply Subtype.ext
  have hl := raw_word_length w.val
  rw [w.property.1, w.property.2.1] at hl
  change w.val = []
  exact List.length_eq_zero_iff.mp (by simpa using hl)

@[simp] theorem zero_valleys {a b : ℕ} (w : RawRationalWord a b 0) : ValleySet w = ∅ := by
  rw [zero_word w]
  rfl

theorem zero_face {a b : ℕ} (S : Face) : IsFace a b 0 S ↔ S = ∅ := by
  constructor
  · rintro ⟨w, rfl⟩
    exact zero_valleys w
  · rintro rfl
    exact ⟨emptyWord a b, zero_valleys _⟩

theorem zero_row {a b i : ℕ} (S : Face) : Row a b 0 S i ↔ S = ∅ ∧ i = 0 := by
  have hsingle : IsFacet a b 0 ∅ := by
    refine ⟨(zero_face _).mpr rfl, ?_⟩
    intro G hG _
    simp [(zero_face G).mp hG]
  constructor
  · intro hi
    obtain ⟨G, hG, hSG, hcard⟩ := hi.1
    have he := (zero_face G).mp hG.1
    constructor
    · exact Finset.subset_empty.mp (he ▸ hSG)
    · simpa [he] using hcard.symm
  · rintro ⟨rfl, rfl⟩
    constructor
    · exact ⟨∅, hsingle, Finset.Subset.rfl, Finset.card_empty⟩
    · rintro k ⟨G, hG, _, rfl⟩
      simp [(zero_face G).mp hG.1]

theorem fTriangle_zero (a b i j : ℕ) :
    fTriangle a b 0 i j = if i = 0 ∧ j = 0 then 1 else 0 := by
  classical
  have hset : {S : Face | IsFace a b 0 S ∧ Row a b 0 S i ∧ S.card = j} =
      {S | S = ∅ ∧ (i = 0 ∧ j = 0)} := by
    ext S
    simp only [Set.mem_ofPred_eq, zero_face, zero_row]
    by_cases hS : S = ∅ <;> simp [hS, eq_comm]
  rw [fTriangle, hset]
  by_cases h : i = 0 ∧ j = 0 <;> simp [h]

private theorem zero_rowFacets (a b i : ℕ) :
    rowFacets a b 0 i = if i = 0 then {emptyWord a b} else ∅ := by
  classical
  have hm (w : RawRationalWord a b 0) : RawMaximal w := by
    intro z _
    simp
  ext w
  by_cases h : i = 0 <;> simp [h, hm, zero_word w, eq_comm]

private theorem zero_interval {a b : ℕ} (w : RawRationalWord a b 0) : interval w = {∅} := by
  simp [interval]

theorem fRow_zero (a b i : ℕ) :
    fRow a b 0 i = if i = 0 then 1 else 0 := by
  rw [fRow, rowFaces, zero_rowFacets]
  by_cases h : i = 0 <;> simp [h, zero_interval]

theorem hTriangle_zero (a b i j : ℕ) :
    hTriangle a b 0 i j = if i = 0 ∧ j = 0 then 1 else 0 := by
  by_cases hi : i = 0
  · by_cases hj : j = 0 <;> simp [hTriangle, hRow, fRow_zero, hi, hj]
  · simp [hTriangle, hRow, fRow_zero, hi]

end RationalDyckBoundary

#print axioms RationalDyckBoundary.threshold_eq_max_ceil
#print axioms RationalDyckBoundary.fTriangle_zero
#print axioms RationalDyckBoundary.hTriangle_zero
