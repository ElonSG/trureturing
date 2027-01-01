import FamilyRefutation

namespace FamilyRefutation

open CostResult Finset

/-- Arbitrarily large additive error even for finite trees. The conclusion
is witnessed by a minimizing codebook, not just an implication from its existence. -/
theorem unbounded_excess (B : ℕ) :
    ∃ (W : Type) (inst : Fintype W) (T : SimpleGraph W) (n : ℕ)
        (F : Finset (Fin (Nat.clog 2 n) → Fin 2)), letI := inst;
      T.IsTree ∧ B < n ∧
      IsLeast {m : ℕ | ∃ S : Finset W, CostCounts.Determines T S ∧ S.card = m} n ∧
      (∃ c, CostCounts.Distinguishes T c) ∧
      F.card = n ∧
      (∀ E : Finset (Fin (Nat.clog 2 n) → Fin 2), E.card = n → weight F ≤ weight E) ∧
      ∀ (c : W → Fin 2) (z : Fin 2), CostCounts.Distinguishes T c →
        B + (n + weight F) < (colorClass c z).card := by
  classical
  let k := B + 4
  have hk : 4 ≤ k := by omega
  have hn : B < 2^k + 1 := by
    have h := Nat.lt_two_pow_self (n := k)
    omega
  have hm : B + 2 < 2^(k-2) := by
    rw [show k - 2 = B + 2 by omega]
    exact Nat.lt_two_pow_self
  obtain ⟨W, inst, T, tree, _, det, hd, gap⟩ := violates k hk
  let _ := inst
  let pool := (univ : Finset (Finset (Fin (Nat.clog 2 (2^k+1)) → Fin 2))).filter
    fun E => E.card = 2^k+1
  have hp : pool.Nonempty := by
    obtain ⟨F, hF, _⟩ := CostShortCode.short_code k hk
    unfold pool
    rw [CostFamilyWords.code_length]
    exact ⟨F, mem_filter.mpr ⟨mem_univ _, hF⟩⟩
  obtain ⟨F, hF, best⟩ := exists_min_image pool weight hp
  have minF : ∀ E : Finset (Fin (Nat.clog 2 (2^k+1)) → Fin 2),
      E.card = 2^k+1 → weight F ≤ weight E :=
    fun E hE => best E (mem_filter.mpr ⟨mem_univ _, hE⟩)
  refine ⟨W, inst, T, 2^k+1, F, tree, hn, det, hd, (mem_filter.mp hF).2, minF, ?_⟩
  intro c z hc
  have lower := gap c z F hc minF
  omega

#print axioms unbounded_excess

end FamilyRefutation
