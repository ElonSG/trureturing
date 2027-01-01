import Family
import CostShortCode

namespace FamilyRefutation

open CostResult

/-- A valid family of codewords already suffices to bound the minimum.
The gap of this certificate is independent of the true optimum. -/
theorem violates (k : ℕ) (hk : 4 ≤ k) :
    ∃ (W : Type) (inst : Fintype W) (T : SimpleGraph W), letI := inst;
      T.IsTree ∧ Fintype.card W = 3 + (k+2)*2^k ∧
      IsLeast {m : ℕ | ∃ S : Finset W, CostCounts.Determines T S ∧ S.card = m} (2^k+1) ∧
      (∃ c, CostCounts.Distinguishes T c) ∧
      ∀ (c : W → Fin 2) (z : Fin 2)
          (F : Finset (Fin (Nat.clog 2 (2^k+1)) → Fin 2)),
        CostCounts.Distinguishes T c →
        (∀ E : Finset (Fin (Nat.clog 2 (2^k+1)) → Fin 2), E.card = 2^k+1 → weight F ≤ weight E) →
        2^(k-2) - 2 + (2^k+1 + weight F) ≤ (colorClass c z).card := by
  obtain ⟨W, inst, T, tree, size, det, cost⟩ := CostTrees.family k (by omega)
  let _ := inst
  obtain ⟨c, _, hc, _⟩ := cost.1
  refine ⟨W, inst, T, tree, size, det, ⟨c, hc⟩, ?_⟩
  rw [CostFamilyWords.code_length]
  intro c z F hc hmin
  have lower := cost.2 (show (CostTrees.colorClass c z).card ∈
      {m : ℕ | ∃ (c : W → Fin 2) (z : Fin 2),
        CostTrees.Distinguishes T c ∧ (CostTrees.colorClass c z).card = m} from
      ⟨c, z, hc, rfl⟩)
  change 2^k+1+k*2^(k-1) ≤ (colorClass c z).card at lower
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k-3, by omega⟩
  have upper := hmin (CostShortCode.family m) (CostShortCode.family_card m)
  rw [CostShortCode.family_weight] at upper
  rw [show m+3-2 = m+1 by omega]
  rw [show m+3-1 = m+2 by omega] at lower
  have hp : 2 ≤ (2 : ℕ)^m := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) (show 1 ≤ m by omega)
  ring_nf at upper lower ⊢
  omega

theorem refutes (k : ℕ) (hk : 4 ≤ k) : ¬ conjecture41 := by
  obtain ⟨W, inst, T, _, _, det, hw, gap⟩ := violates k hk
  let _ := inst
  intro h
  obtain ⟨c, z, F, hc, _, bound, minimum⟩ := h W inst T (2^k+1) hw det
  have strict := gap c z F hc minimum
  have hp : 4 ≤ (2 : ℕ)^(k-2) := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) (show 2 ≤ k - 2 by omega)
  omega

#print axioms violates
#print axioms refutes
end FamilyRefutation
