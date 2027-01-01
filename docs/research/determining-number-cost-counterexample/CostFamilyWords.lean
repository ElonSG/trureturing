import Mathlib

namespace CostFamilyWords

private def fixedCoordinate (k : ℕ) (p : Fin (k + 1)) (z : Fin 2) :
    {w : Fin (k + 1) → Fin 2 // w p = z} ≃ (Fin k → Fin 2) where
  toFun w := p.removeNth w.val
  invFun w := ⟨p.insertNth z w, by simp⟩
  left_inv w := by
    apply Subtype.ext
    change p.insertNth z (p.removeNth w.val) = w.val
    calc
      p.insertNth z (p.removeNth w.val) =
          p.insertNth (w.val p) (p.removeNth w.val) :=
        congrArg (fun t => p.insertNth t (p.removeNth w.val)) w.property.symm
      _ = w.val := Fin.insertNth_self_removeNth p w.val
  right_inv w := by simp

theorem occurrences (k : ℕ) (z : Fin 2) :
    Fintype.card {q : (Fin (k + 1) → Fin 2) × Fin (k + 1) // q.1 q.2 = z} =
      (k + 1) * 2 ^ k := by
  let byPosition :
      {q : (Fin (k + 1) → Fin 2) × Fin (k + 1) // q.1 q.2 = z} ≃
      Σ p : Fin (k + 1), {w : Fin (k + 1) → Fin 2 // w p = z} :=
    { toFun := fun q => ⟨q.val.2, q.val.1, q.property⟩
      invFun := fun q => ⟨(q.2.val, q.1), q.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr byPosition, Fintype.card_sigma]
  simp only [Fintype.card_congr (fixedCoordinate k _ z), Fintype.card_fun,
    Fintype.card_fin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]

theorem code_length (k : ℕ) : Nat.clog 2 (2 ^ k + 1) = k + 1 := by
  have hbase : 1 < (2 : ℕ) := by decide
  have hp : 0 < (2 : ℕ) ^ k := pow_pos (by decide) k
  apply le_antisymm
  · apply (Nat.clog_le_iff_le_pow hbase).2
    rw [pow_succ]
    omega
  · exact (Nat.lt_clog_iff_pow_lt hbase).2 (Nat.lt_succ_self _)

end CostFamilyWords
