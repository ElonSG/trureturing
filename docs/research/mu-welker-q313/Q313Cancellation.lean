import RationalDyckIntervals
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace Q313Cancellation

open Finset

variable {α : Type*} [DecidableEq α]

/-- The choices lying between the required and allowed valleys. -/
def between (required allowed : Finset α) : Finset (Finset α) :=
  allowed.powerset.filter fun chosen => required ⊆ chosen

@[simp] theorem mem_between {required allowed chosen : Finset α} :
    chosen ∈ between required allowed ↔ required ⊆ chosen ∧ chosen ⊆ allowed := by
  simp [between, and_comm]

def level (required allowed : Finset α) (j : ℕ) : Finset (Finset α) :=
  (between required allowed).filter fun chosen => chosen.card = j

@[simp] theorem mem_level {required allowed chosen : Finset α} {j : ℕ} :
    chosen ∈ level required allowed j ↔
      required ⊆ chosen ∧ chosen ⊆ allowed ∧ chosen.card = j := by
  simp [level, and_assoc]

/-- A choice of j valleys is determined by the allowed valleys omitted from it. -/
theorem card_level {required allowed : Finset α} (h : required ⊆ allowed)
    {j : ℕ} (hj : j ≤ allowed.card) :
    (level required allowed j).card =
      (allowed.card - required.card).choose (allowed.card - j) := by
  rw [← card_sdiff_of_subset h, ← card_powersetCard]
  refine card_bij (fun chosen _ => allowed \ chosen) ?_ ?_ ?_
  · intro chosen hc
    obtain ⟨hr, ha, hcard⟩ := mem_level.mp hc
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff_right _ hr, by
      rw [card_sdiff_of_subset ha, hcard]⟩
  · intro chosen hc other ho he
    have he' := congrArg (fun t : Finset α => allowed \ t) he
    simpa only [Finset.sdiff_sdiff_eq_self (mem_level.mp hc).2.1,
      Finset.sdiff_sdiff_eq_self (mem_level.mp ho).2.1] using he'
  · intro omitted ho
    obtain ⟨ha, hcard⟩ := mem_powersetCard.mp ho
    have hos : omitted ⊆ allowed := ha.trans sdiff_subset
    refine ⟨allowed \ omitted, mem_level.mpr ⟨?_, sdiff_subset, ?_⟩,
      Finset.sdiff_sdiff_eq_self hos⟩
    · intro x hx
      exact mem_sdiff.mpr ⟨h hx, fun hm => (mem_sdiff.mp (ha hm)).2 hx⟩
    · rw [card_sdiff_of_subset hos, hcard]
      omega

private def toggle (x : α) (S : Finset α) : Finset α :=
  if x ∈ S then S.erase x else insert x S

private theorem toggle_involutive (x : α) (S : Finset α) :
    toggle x (toggle x S) = S := by
  by_cases hx : x ∈ S
  · simp [toggle, hx, insert_erase hx]
  · simp [toggle, hx, erase_insert hx]

private theorem toggle_mem_between {required allowed S : Finset α}
    {x : α} (hx : x ∈ allowed \ required) (hS : S ∈ between required allowed) :
    toggle x S ∈ between required allowed := by
  obtain ⟨ha, hr⟩ := mem_sdiff.mp hx
  obtain ⟨hsr, hsa⟩ := mem_between.mp hS
  unfold toggle
  split
  · exact mem_between.mpr
      ⟨fun y hy => mem_erase.mpr ⟨fun he => hr (he ▸ hy), hsr hy⟩,
        (erase_subset _ _).trans hsa⟩
  · exact mem_between.mpr
      ⟨hsr.trans (subset_insert _ _), insert_subset_iff.mpr ⟨ha, hsa⟩⟩

private theorem toggle_ne (x : α) (S : Finset α) : toggle x S ≠ S := by
  by_cases hx : x ∈ S
  · intro he
    have hmiss : x ∉ toggle x S := by simp [toggle, hx]
    exact hmiss (he.symm ▸ hx)
  · intro he
    have hhit : x ∈ toggle x S := by simp [toggle, hx]
    exact hx (he ▸ hhit)

private theorem toggle_sign {required allowed S : Finset α}
    {x : α} (hx : x ∈ allowed \ required) (hS : S ∈ between required allowed) :
    (-1 : ℤ) ^ (allowed.card - (toggle x S).card) =
      -((-1 : ℤ) ^ (allowed.card - S.card)) := by
  obtain ⟨ha, _⟩ := mem_sdiff.mp hx
  have hsub := (mem_between.mp hS).2
  have hle := card_le_card hsub
  by_cases hs : x ∈ S
  · rw [toggle, ite_eq_left hs, card_erase_of_mem hs]
    have hp : 0 < S.card := card_pos.mpr ⟨x, hs⟩
    rw [show allowed.card - (S.card - 1) = (allowed.card - S.card) + 1 by omega,
      pow_succ, mul_neg_one]
  · rw [toggle, ite_eq_right hs, card_insert_of_notMem hs]
    have hb := card_le_card (insert_subset_iff.mpr ⟨ha, hsub⟩)
    rw [card_insert_of_notMem hs] at hb
    rw [show allowed.card - S.card = (allowed.card - (S.card + 1)) + 1 by omega,
      pow_succ, mul_neg_one, neg_neg]

/-- Toggle one optional valley. The only surviving interval has no optional valleys. -/
theorem signed_between {required allowed : Finset α} (h : required ⊆ allowed) :
    (∑ S ∈ between required allowed, (-1 : ℤ) ^ (allowed.card - S.card)) =
      if allowed = required then 1 else 0 := by
  classical
  by_cases he : allowed = required
  · subst allowed
    have hone : between required required = {required} := by
      ext S
      simp only [mem_between, mem_singleton]
      exact ⟨fun hS => Subset.antisymm hS.2 hS.1, fun hS => hS ▸ ⟨Subset.rfl, Subset.rfl⟩⟩
    simp [hone]
  · rw [ite_eq_right he]
    have hfail : ¬ allowed ⊆ required := fun h' => he (Subset.antisymm h' h)
    obtain ⟨x, hx⟩ := sdiff_nonempty.mpr hfail
    refine sum_involution (fun S _ => toggle x S) ?_ ?_ ?_ ?_
    · intro S hS
      rw [toggle_sign hx hS, add_neg_cancel]
    · exact fun S _ _ => toggle_ne x S
    · exact fun _ hS => toggle_mem_between hx hS
    · exact fun S _ => toggle_involutive x S

/-- Count the same signed choices before and after grouping by their outer subset. -/
theorem weighted_level {required allowed : Finset α} (h : required ⊆ allowed)
    {j : ℕ} (hj : j ≤ allowed.card) :
    (∑ k ∈ range (j + 1),
      (-1 : ℤ) ^ (j - k) * ((allowed.card - k).choose (j - k) : ℤ) *
        ((level required allowed k).card : ℤ)) =
      if required.card = j then 1 else 0 := by
  classical
  let chooseOuter (S : Finset α) := level S allowed j
  let bounded := (between required allowed).filter fun S => S.card ≤ j
  have hcount (S : Finset α) (hS : S ∈ bounded) :
      ((chooseOuter S).card : ℤ) = ((allowed.card - S.card).choose (j - S.card) : ℤ) := by
    obtain ⟨hs, hc⟩ := mem_filter.mp hS
    change ((level S allowed j).card : ℤ) = _
    rw [card_level (mem_between.mp hs).2 hj]
    congr 1
    have hsu := card_le_card (mem_between.mp hs).2
    have hdiff : j - S.card ≤ allowed.card - S.card := by omega
    rw [← Nat.choose_symm hdiff]
    congr 1
    omega
  calc
    _ = ∑ S ∈ bounded, (-1 : ℤ) ^ (j - S.card) * ((chooseOuter S).card : ℤ) := by
      simp_rw [← sum_fiberwise_of_maps_to
        (s := bounded) (t := range (j + 1)) (g := card)
        (fun S hS => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hS).2))]
      apply sum_congr rfl
      intro k hk
      have hk' : k ≤ j := Nat.le_of_lt_succ (mem_range.mp hk)
      have he : {S ∈ bounded | S.card = k} = level required allowed k := by
        ext S
        simp only [bounded, mem_filter, mem_level, mem_between]
        aesop
      apply Eq.symm
      calc
        _ = ∑ _S ∈ {S ∈ bounded | S.card = k},
            (-1 : ℤ) ^ (j - k) * ((allowed.card - k).choose (j - k) : ℤ) := by
          apply sum_congr rfl
          intro S hS
          obtain ⟨hs, rfl⟩ := mem_filter.mp hS
          rw [hcount S hs]
        _ = _ := by
          rw [he]
          simp [mul_comm]
    _ = ∑ S ∈ bounded, ∑ _T ∈ chooseOuter S, (-1 : ℤ) ^ (j - S.card) := by
      apply sum_congr rfl
      intro S _
      simp [mul_comm]
    _ = ∑ T ∈ level required allowed j,
        ∑ S ∈ between required T, (-1 : ℤ) ^ (T.card - S.card) := by
      calc
        _ = ∑ T ∈ level required allowed j,
            ∑ S ∈ between required T, (-1 : ℤ) ^ (j - S.card) := by
          apply sum_comm'
          intro S T
          simp only [bounded, chooseOuter, mem_filter, mem_between, mem_level]
          constructor
          · rintro ⟨⟨⟨hrs, hsa⟩, hsize⟩, hst, hta, ht⟩
            exact ⟨⟨hrs, hst⟩, hrs.trans hst, hta, ht⟩
          · rintro ⟨⟨hrs, hst⟩, hrt, hta, ht⟩
            exact ⟨⟨⟨hrs, hst.trans hta⟩, ht ▸ card_le_card hst⟩, hst, hta, ht⟩
        _ = _ := by
          apply sum_congr rfl
          intro T hT
          rw [(mem_level.mp hT).2.2]
    _ = _ := by
      calc
        _ = ∑ T ∈ level required allowed j, if T = required then (1 : ℤ) else 0 := by
          apply sum_congr rfl
          intro T hT
          exact signed_between (mem_level.mp hT).1
        _ = _ := by
          rw [sum_ite_eq']
          simp [h]

end Q313Cancellation

#print axioms Q313Cancellation.card_level
#print axioms Q313Cancellation.signed_between
#print axioms Q313Cancellation.weighted_level
