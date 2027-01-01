import CostCounts

namespace CostResult

open CostGraph CostGraph.V CostSymmetry CostCounts SimpleGraph Finset

noncomputable def codes : Fin 16 ≃ (Fin 4 → Fin 2) :=
  Fintype.equivOfCardEq (by simp)

noncomputable def coloring : V → Fin 2
  | hub => 0
  | direct t => t
  | stem i j => codes i j
  | leaf _ t => t

theorem coloring_distinguishes : Distinguishes G coloring := by
  intro f hf
  have hs (i : Fin 16) (j : Fin 4) : f (stem i j) = stem i j := by
    obtain ⟨k,hk⟩ := image_stems f i
    have hci : codes k = codes i := by
      funext j
      have h := hf (stem i j)
      rw [hk j] at h
      exact h
    simpa [codes.injective hci] using hk j
  intro v
  cases v with
  | hub => exact center_fixed f
  | stem i j => exact hs i j
  | direct t =>
      obtain ⟨s,h⟩ := image_direct f t
      have h' := hf (direct t)
      rw [h] at h'
      change s = t at h'
      simpa [h'] using h
  | leaf i t =>
      obtain ⟨s,h⟩ := image_leaf f (hs i 3) t
      have h' := hf (leaf i t)
      rw [h] at h'
      change s = t at h'
      simpa [h'] using h

def colorClass {W : Type*} [Fintype W] (c : W → Fin 2) (z : Fin 2) : Finset W :=
  univ.filter (fun v => c v = z)

theorem words_card (z : Fin 2) :
    Fintype.card {p : (Fin 4 → Fin 2) × Fin 4 // p.1 p.2 = z} = 32 := by
  fin_cases z <;> decide

private noncomputable def wordEquiv (c : V → Fin 2) (hc : Distinguishes G c) :
    Fin 16 ≃ (Fin 4 → Fin 2) := by
  have hs : Function.Surjective (codes.symm ∘ word c) :=
    Finite.surjective_of_injective (codes.symm.injective.comp (words_distinct c hc))
  refine Equiv.ofBijective (word c) ⟨words_distinct c hc, ?_⟩
  intro y
  obtain ⟨x,hx⟩ := hs (codes.symm y)
  exact ⟨x,codes.symm.injective hx⟩

theorem color_lower (c : V → Fin 2) (hc : Distinguishes G c) (z : Fin 2) :
    49 ≤ (colorClass c z).card := by
  classical
  let e := wordEquiv c hc
  let Pair := Option (Fin 16)
  let WordPos := {p : (Fin 4 → Fin 2) × Fin 4 // p.1 p.2 = z}
  have hit (i : Pair) : ∃ t : Fin 2, c (pairVertex i t) = z :=
    CostCounts.pair_choice c hc i z
  let f : Pair ⊕ WordPos → (colorClass c z : Type) :=
    fun p => match p with
    | .inl i => ⟨pairVertex i (hit i).choose, mem_filter.mpr ⟨mem_univ _,(hit i).choose_spec⟩⟩
    | .inr q => ⟨stem (e.symm q.val.1) q.val.2, mem_filter.mpr ⟨mem_univ _,by
        have h := congrFun (e.apply_symm_apply q.val.1) q.val.2
        exact h.trans q.property⟩⟩
  have hf : Function.Injective f := by
    intro u v h
    have he := congrArg Subtype.val h
    cases u with
    | inl i =>
        cases v with
        | inl j =>
            change pairVertex i (hit i).choose = pairVertex j (hit j).choose at he
            exact congrArg Sum.inl (congrArg Prod.fst (pairVertex_inj (a₁ := (i,(hit i).choose)) (a₂ := (j,(hit j).choose)) he))
        | inr j =>
            change pairVertex i (hit i).choose = stem (e.symm j.val.1) j.val.2 at he
            cases i <;> contradiction
    | inr i =>
        cases v with
        | inl j =>
            change stem (e.symm i.val.1) i.val.2 = pairVertex j (hit j).choose at he
            cases j <;> contradiction
        | inr j =>
            change stem (e.symm i.val.1) i.val.2 = stem (e.symm j.val.1) j.val.2 at he
            obtain ⟨h₁,h₂⟩ := stem.inj he
            exact congrArg Sum.inr (Subtype.ext (Prod.ext (e.symm.injective h₁) h₂))
  have hcard := Fintype.card_le_of_injective f hf
  simpa only [Pair, WordPos, Fintype.card_sum,Fintype.card_option,Fintype.card_fin,Fintype.card_coe,
    words_card] using hcard

theorem determining_exact :
    IsLeast {m : ℕ | ∃ S : Finset V, Determines G S ∧ S.card = m} 17 :=
  ⟨⟨determiningSet, determining_upper, determining_card⟩,
    fun _ ⟨S,hS,hm⟩ => hm ▸ determining_lower S hS⟩

theorem cost_exact :
    IsLeast {m : ℕ | ∃ (c : V → Fin 2) (z : Fin 2),
      Distinguishes G c ∧ (colorClass c z).card = m} 49 := by
  have h0 := color_lower coloring coloring_distinguishes 0
  have h1 := color_lower coloring coloring_distinguishes 1
  have hn (v : V) : (¬coloring v = 0) ↔ coloring v = 1 :=
    (by decide : ∀ t : Fin 2, (¬t = 0) ↔ t = 1) (coloring v)
  have he : (univ.filter (fun v : V => ¬coloring v = 0)) = colorClass coloring 1 := by
    ext v
    simp [colorClass, hn v]
  have hs := card_filter_add_card_filter_not (s := (univ : Finset V))
    (fun v => coloring v = 0)
  rw [he, card_univ, vertex_count] at hs
  change (colorClass coloring 0).card + (colorClass coloring 1).card = 99 at hs
  refine ⟨?_,fun _ ⟨c,z,hc,hm⟩ => hm ▸ color_lower c hc z⟩
  by_cases h : (colorClass coloring 0).card = 49
  · exact ⟨coloring,0,coloring_distinguishes,h⟩
  · exact ⟨coloring,1,coloring_distinguishes,by omega⟩

def wordWeight {k : ℕ} (w : Fin k → Fin 2) : ℕ :=
  (univ.filter (fun j => w j = 1)).card

def weight {k : ℕ} (W : Finset (Fin k → Fin 2)) : ℕ :=
  ∑ w ∈ W, wordWeight w

/-- The universal upper-bound assertion in Conjecture 4.1. The minimizing
family supplies the paper's f(n), and the minimum over colors supplies ρ. -/
def conjecture41 : Prop :=
  ∀ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (n : ℕ),
    (∃ c, Distinguishes H c) →
    IsLeast {m : ℕ | ∃ S : Finset W, Determines H S ∧ S.card = m} n →
    ∃ (c : W → Fin 2) (z : Fin 2)
      (F : Finset (Fin (Nat.clog 2 n) → Fin 2)),
      Distinguishes H c ∧ F.card = n ∧ (colorClass c z).card ≤ n + weight F ∧
      (∀ E : Finset (Fin (Nat.clog 2 n) → Fin 2), E.card = n → weight F ≤ weight E)

private def wordFamily : Finset (Fin 5 → Fin 2) :=
  univ.filter (fun w => wordWeight w ≤ 2) ∪ {fun j => if j < 3 then 1 else 0}

theorem smallFamily : wordFamily.card = 17 ∧ weight wordFamily = 28 := by decide

theorem binary_weight_exact :
    IsLeast {m : ℕ | ∃ F : Finset (Fin 5 → Fin 2), F.card = 17 ∧ weight F = m} 28 := by
  refine ⟨⟨wordFamily,smallFamily⟩,?_⟩
  rintro m ⟨F,hF,hm⟩
  have hbound : (∑ w : Fin 5 → Fin 2, (3 - wordWeight w)) = 23 := by decide
  have hle : (∑ w ∈ F, (3 - wordWeight w)) ≤ 23 := by
    rw [← hbound]
    exact sum_le_sum_of_subset (subset_univ F)
  have hs : (∑ _w ∈ F, 3) ≤ ∑ w ∈ F, (wordWeight w + (3 - wordWeight w)) := by
    apply sum_le_sum
    intro w _
    omega
  rw [sum_add_distrib, ← weight, hm] at hs
  simp [hF] at hs
  omega

private theorem clog17 : Nat.clog 2 17 = 5 := by decide

theorem refutation : ¬ conjecture41 := by
  intro h
  have h17 := h V inferInstance G 17 ⟨coloring,coloring_distinguishes⟩ determining_exact
  rw [clog17] at h17
  obtain ⟨c,z,F,hc,_,hbound,hmin⟩ := h17
  have hlow := color_lower c hc z
  have hF : weight F ≤ 28 := (hmin wordFamily smallFamily.1).trans_eq smallFamily.2
  omega

end CostResult

#print axioms CostResult.refutation
#print axioms CostResult.cost_exact
#print axioms CostResult.binary_weight_exact
#print axioms CostGraph.tree
