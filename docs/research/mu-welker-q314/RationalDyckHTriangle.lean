import RationalDyckIntervals
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Coeff

namespace RationalDyckHTriangle

open Finset Polynomial RationalDyckWordBridge RationalDyckRestriction
  RationalDyckIntervals RationalDyckFTriangle

noncomputable def rowFacets (a b n i : ℕ) : Finset (RawRationalWord a b n) := by
  classical
  let _ := Fintype.ofFinite (RawRationalWord a b n)
  exact Finset.univ.filter fun w => RawMaximal w ∧ (ValleySet w).card = i

@[simp] theorem mem_rowFacets {a b n i : ℕ} (w : RawRationalWord a b n) :
    w ∈ rowFacets a b n i ↔ RawMaximal w ∧ (ValleySet w).card = i := by
  classical
  simp [rowFacets]

noncomputable def interval {a b n : ℕ} (w : RawRationalWord a b n) : Finset Face :=
  ((ValleySet w \ restrictionSet w).powerset).image fun D => ValleySet w \ D

theorem mem_interval {a b n : ℕ} (w : RawRationalWord a b n) (S : Face) :
    S ∈ interval w ↔ restrictionSet w ⊆ S ∧ S ⊆ ValleySet w := by
  rw [interval, Finset.mem_image]
  constructor
  · rintro ⟨D, hD, rfl⟩
    refine ⟨?_, Finset.sdiff_subset⟩
    intro e he
    exact Finset.mem_sdiff.mpr ⟨restriction_subset w he,
      fun hf => (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hD hf)).2 he⟩
  · rintro ⟨hR, hS⟩
    exact ⟨ValleySet w \ S,
      Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff_right (ValleySet w) hR), Finset.sdiff_sdiff_eq_self hS⟩

noncomputable def rowFaces (a b n i : ℕ) : Finset Face :=
  (rowFacets a b n i).biUnion interval

theorem rowFaces_spec {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (i : ℕ) (S : Face) :
    S ∈ rowFaces a b n i ↔ IsFace a b n S ∧ Row a b n S i := by
  rw [rowFaces, Finset.mem_biUnion]
  constructor
  · rintro ⟨w, hw, hS⟩
    have ⟨hf, hc⟩ := (mem_rowFacets w).mp hw
    have ⟨hR, hsub⟩ := (mem_interval w S).mp hS
    have he := (earliest_iff_interval ha hb hn).mpr ⟨hf, hR, hsub⟩
    exact ⟨subface ha hb hn w hsub, hc ▸ row_of_earliest ha hb hn he⟩
  · rintro ⟨hS, hi⟩
    obtain ⟨w, hw, hrow⟩ := earliest_exists_row ha hb hn hS
    have hc := le_antisymm (hi.2 hrow.1) (hrow.2 hi.1)
    have he := (earliest_iff_interval ha hb hn).mp hw
    exact ⟨w, (mem_rowFacets w).mpr ⟨hw.1, hc⟩, (mem_interval w S).mpr ⟨he.2.1, he.2.2⟩⟩

/-- The coefficient of the row index in the source's two-variable f-polynomial. -/
noncomputable def fRow (a b n i : ℕ) : ℤ[X] :=
  ∑ S ∈ rowFaces a b n i, X ^ (i - S.card)

theorem fRow_coeff {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    {i j : ℕ} (hji : j ≤ i) :
    (fRow a b n i).coeff (i - j) = fTriangle a b n i j := by
  classical
  have hle (S : Face) (hS : S ∈ rowFaces a b n i) : S.card ≤ i := by
    obtain ⟨G, _, hsub, hcard⟩ := ((rowFaces_spec ha hb hn i S).mp hS).2.1
    exact hcard ▸ Finset.card_le_card hsub
  let L := (rowFaces a b n i).filter fun S => S.card = j
  have hL : (L : Set Face) = {S | IsFace a b n S ∧ Row a b n S i ∧ S.card = j} := by
    ext S
    simp [L, rowFaces_spec ha hb hn, and_assoc]
  rw [fRow, Polynomial.finsetSum_coeff, fTriangle, ← hL, Set.ncard_coe_finset]
  simp only [Polynomial.coeff_X_pow]
  rw [show (L.card : ℤ) = ∑ S ∈ L, (1 : ℤ) by simp, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S hS
  have hs := hle S hS
  have he : i - j = i - S.card ↔ S.card = j := by omega
  simp only [he]

private theorem sum_interval {a b n i : ℕ} (w : RawRationalWord a b n)
    (hi : (ValleySet w).card = i) :
    (∑ S ∈ interval w, (X : ℤ[X]) ^ (i - S.card)) =
      (X + 1) ^ (i - (restrictionSet w).card) := by
  classical
  rw [interval, Finset.sum_image]
  · calc
      _ = ∑ D ∈ (ValleySet w \ restrictionSet w).powerset, (X : ℤ[X]) ^ D.card := by
        apply Finset.sum_congr rfl
        intro D hD
        have hsub : D ⊆ ValleySet w :=
          (Finset.mem_powerset.mp hD).trans Finset.sdiff_subset
        rw [← hi, ← Finset.card_sdiff_of_subset Finset.sdiff_subset,
          Finset.sdiff_sdiff_eq_self hsub]
      _ = _ := by
        simpa [Finset.card_sdiff_of_subset (restriction_subset w), hi] using
          (Finset.sum_pow_mul_eq_add_pow (X : ℤ[X]) 1 (ValleySet w \ restrictionSet w))
  · intro D hD E hE he
    have hsubD : D ⊆ ValleySet w := (Finset.mem_powerset.mp hD).trans Finset.sdiff_subset
    have hsubE : E ⊆ ValleySet w := (Finset.mem_powerset.mp hE).trans Finset.sdiff_subset
    apply_fun (fun S : Face => ValleySet w \ S) at he
    rwa [Finset.sdiff_sdiff_eq_self hsubD, Finset.sdiff_sdiff_eq_self hsubE] at he

theorem fRow_eq_facet_sum {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n) (i : ℕ) :
    fRow a b n i = ∑ w ∈ rowFacets a b n i, (X + 1) ^ (i - (restrictionSet w).card) := by
  classical
  rw [fRow, rowFaces, Finset.sum_biUnion]
  · exact Finset.sum_congr rfl (fun w hw => sum_interval w ((mem_rowFacets w).mp hw).2)
  · intro v hv w hw hne
    refine Finset.disjoint_left.mpr ?_
    intro S hSv hSw
    have heV := (mem_interval v S).mp hSv
    have heW := (mem_interval w S).mp hSw
    have hv' := (earliest_iff_interval ha hb hn).mpr ⟨((mem_rowFacets v).mp hv).1, heV.1, heV.2⟩
    have hw' := (earliest_iff_interval ha hb hn).mpr ⟨((mem_rowFacets w).mp hw).1, heW.1, heW.2⟩
    exact hne (earliest_unique ha hb hn hv' hw')

/-- The source's actual substitution, applied in the y variable of a fixed row. -/
noncomputable def hRow (a b n i : ℕ) : ℤ[X] :=
  (fRow a b n i).comp (X - 1)

theorem hRow_eq_facet_sum {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n) (i : ℕ) :
    hRow a b n i = ∑ w ∈ rowFacets a b n i, X ^ (i - (restrictionSet w).card) := by
  rw [hRow, fRow_eq_facet_sum ha hb hn]
  change Polynomial.compRingHom (X - 1)
    (∑ w ∈ rowFacets a b n i, (X + 1) ^ (i - (restrictionSet w).card)) = _
  simp

noncomputable def hTriangle (a b n i j : ℕ) : ℤ :=
  if j ≤ i then (hRow a b n i).coeff (i - j) else 0

theorem hTriangle_eq_card_restriction {a b n : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hn : 0 < n) (i j : ℕ) :
    hTriangle a b n i j =
      ({w : RawRationalWord a b n |
        RawMaximal w ∧ (ValleySet w).card = i ∧ (restrictionSet w).card = j}.ncard : ℤ) := by
  classical
  let L := (rowFacets a b n i).filter fun w => (restrictionSet w).card = j
  have hL : (L : Set (RawRationalWord a b n)) = {w |
      RawMaximal w ∧ (ValleySet w).card = i ∧ (restrictionSet w).card = j} := by
    ext w
    simp [L, and_assoc]
  have hle (w : RawRationalWord a b n) (hw : w ∈ rowFacets a b n i) :
      (restrictionSet w).card ≤ i :=
    ((mem_rowFacets w).mp hw).2 ▸ Finset.card_le_card (restriction_subset w)
  rw [← hL, Set.ncard_coe_finset]
  by_cases hji : j ≤ i
  · rw [hTriangle, ite_eq_left hji, hRow_eq_facet_sum ha hb hn, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_X_pow]
    rw [show (L.card : ℤ) = ∑ w ∈ L, (1 : ℤ) by simp, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro w hw
    have hs := hle w hw
    have he : i - j = i - (restrictionSet w).card ↔ (restrictionSet w).card = j := by omega
    simp only [he]
  · rw [hTriangle, ite_eq_right hji]
    have hempty : L = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨hw, hj⟩ := Finset.mem_filter.mp hw
      exact hji (hj ▸ hle w hw)
    simp [hempty]

end RationalDyckHTriangle

#print axioms RationalDyckHTriangle.fRow_coeff
#print axioms RationalDyckHTriangle.hTriangle_eq_card_restriction
