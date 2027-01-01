import CostFamilyWords
import CostResult

namespace CostShortCode

open CostResult Finset

private def push {n : ℕ} (b : Fin 2) (w : Fin n → Fin 2) : Fin (n + 1) → Fin 2 :=
  Fin.cons (α := fun _ => Fin 2) b w

private theorem push_eq {n : ℕ} (b c : Fin 2) (w v : Fin n → Fin 2) :
    push b w = push c v ↔ b = c ∧ w = v := by
  exact Fin.cons_inj (α := fun _ => Fin 2)

private theorem push_weight {n : ℕ} (b : Fin 2) (w : Fin n → Fin 2) :
    wordWeight (push b w) = (if b = 1 then 1 else 0) + wordWeight w := by
  unfold wordWeight
  rw [card_filter, Fin.sum_univ_succ, card_filter]
  simp [push]

private theorem totalWeight (m : ℕ) :
    ∑ w : Fin (m + 1) → Fin 2, wordWeight w = (m + 1) * 2 ^ m := by
  rw [← CostFamilyWords.occurrences m 1, Fintype.card_subtype, card_filter,
    Fintype.sum_prod_type]
  simp only [wordWeight, card_filter]

private def bit (p i : Fin 4) : Fin 2 := if p = i then 1 else 0

private def code {m : ℕ} (q : Fin 4 × (Fin (m + 1) → Fin 2)) :
    Fin (m + 4) → Fin 2 :=
  push (bit q.1 1) (push (bit q.1 2) (push (bit q.1 3) q.2))

private theorem uniqueCode (m : ℕ) : Function.Injective (code (m := m)) := by
  have ht : ∀ p q : Fin 4, bit p 1 = bit q 1 → bit p 2 = bit q 2 →
      bit p 3 = bit q 3 → p = q := by decide
  rintro ⟨p,w⟩ ⟨q,v⟩ h
  simp only [code, push_eq] at h
  exact Prod.ext (ht p q h.1 h.2.1 h.2.2.1) h.2.2.2

private def extra (m : ℕ) : Fin (m + 4) → Fin 2 :=
  push 1 (push 1 (push 0 (fun _ : Fin (m + 1) => 0)))

private theorem extra_new (m : ℕ) :
    extra m ∉ (univ.image (code (m := m))) := by
  rintro h
  obtain ⟨⟨p,w⟩,_,he⟩ := mem_image.mp h
  simp only [code, extra, push_eq] at he
  exact (by decide : ∀ p : Fin 4, bit p 1 = 1 → bit p 2 ≠ 1) p he.1 he.2.1

private def prefixWeight (p : Fin 4) : ℕ :=
  (if bit p 1 = 1 then 1 else 0) + (if bit p 2 = 1 then 1 else 0) +
    (if bit p 3 = 1 then 1 else 0)

private theorem image_weight (m : ℕ) :
    weight (univ.image (code (m := m))) = 2 ^ (m + 1) * 3 + 4 * ((m + 1) * 2 ^ m) := by
  have h (q : Fin 4 × (Fin (m + 1) → Fin 2)) :
      wordWeight (code q) = prefixWeight q.1 + wordWeight q.2 := by
    simp only [code, push_weight, prefixWeight, add_assoc]
  have hp : ∑ p : Fin 4, prefixWeight p = 3 := by decide
  unfold weight
  rw [sum_image (uniqueCode m).injOn, Fintype.sum_prod_type]
  simp only [h, sum_add_distrib, totalWeight, sum_const, card_univ,
    Fintype.card_fun, Fintype.card_fin, smul_eq_mul, ← mul_sum, hp]

def family (m : ℕ) : Finset (Fin (m + 4) → Fin 2) :=
  insert (extra m) (univ.image (code (m := m)))

theorem family_card (m : ℕ) : (family m).card = 2 ^ (m + 3) + 1 := by
  rw [family, card_insert_of_notMem (extra_new m), card_image_of_injective _ (uniqueCode m)]
  simp only [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  ring

theorem family_weight (m : ℕ) : weight (family m) =
    2 + (2 ^ (m + 1) * 3 + 4 * ((m + 1) * 2 ^ m)) := by
  have he : wordWeight (extra m) = 2 := by
    have hz : wordWeight (fun _ : Fin (m + 1) => 0) = 0 := by simp [wordWeight]
    simp [extra, push_weight, hz]
  unfold family weight
  rw [sum_insert (extra_new m), he, ← weight, image_weight]

theorem short_code (k : ℕ) (hk : 4 ≤ k) :
    ∃ F : Finset (Fin (k + 1) → Fin 2),
      F.card = 2 ^ k + 1 ∧ weight F < k * 2 ^ (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  refine ⟨family m, family_card m, ?_⟩
  rw [family_weight, show m + 3 - 1 = m + 2 by omega]
  have hp : 2 ^ 1 ≤ (2 : ℕ) ^ m := Nat.pow_le_pow_right (by decide) (by omega)
  ring_nf
  omega

#print axioms short_code

end CostShortCode
