import CostSymmetry

namespace CostCounts

open CostGraph CostGraph.V CostSymmetry SimpleGraph Finset

def Determines {W : Type*} (H : SimpleGraph W) (S : Finset W) : Prop :=
  ∀ f : H ≃g H, (∀ v ∈ S, f v = v) → ∀ v, f v = v

def Distinguishes {W : Type*} (H : SimpleGraph W) (c : W → Fin 2) : Prop :=
  ∀ f : H ≃g H, (∀ v, c (f v) = c v) → ∀ v, f v = v

theorem flip_nontrivial (i : Option (Fin 16)) :
    leafFlip i (pairVertex i 0) ≠ pairVertex i 0 := by
  rw [flip_same, Equiv.swap_apply_left]
  intro h
  have he := pairVertex_inj (show pairVertex (i,1).1 (i,1).2 =
    pairVertex (i,0).1 (i,0).2 from h)
  exact (by decide : (1 : Fin 2) ≠ 0) (congrArg Prod.snd he)

theorem determining_lower (S : Finset V) (hS : Determines G S) : 17 ≤ S.card := by
  classical
  have hit (i : Option (Fin 16)) : ∃ t : Fin 2, pairVertex i t ∈ S := by
    by_contra! h
    have fixed (v : V) (hv : v ∈ S) : leafFlip i v = v := by
      cases v with
      | hub => exact flip_hub i
      | stem j k => exact flip_stem i j k
      | direct t =>
          change leafFlip i (pairVertex none t) = pairVertex none t
          apply flip_ne
          intro he
          exact h t (by simpa [he,pairVertex] using hv)
      | leaf j t =>
          change leafFlip i (pairVertex (some j) t) = pairVertex (some j) t
          apply flip_ne
          intro he
          exact h t (by simpa [he,pairVertex] using hv)
    exact flip_nontrivial i (hS (leafFlip i) fixed (pairVertex i 0))
  let f (i : Option (Fin 16)) : S := ⟨pairVertex i (hit i).choose,(hit i).choose_spec⟩
  have hf : Function.Injective f := by
    intro i j h
    have he := congrArg Subtype.val h
    exact congrArg Prod.fst (pairVertex_inj
      (a₁ := (i,(hit i).choose)) (a₂ := (j,(hit j).choose)) he)
  have hc := Fintype.card_le_of_injective f hf
  simpa using hc

def determiningSet : Finset V := univ.image (fun i : Option (Fin 16) => pairVertex i 0)

theorem determining_card : determiningSet.card = 17 := by
  have hf : Function.Injective (fun i : Option (Fin 16) => pairVertex i 0) := by
    intro i j h
    exact congrArg Prod.fst (pairVertex_inj (a₁ := (i,0)) (a₂ := (j,0)) h)
  rw [determiningSet, card_image_of_injective _ hf]
  simp

private theorem fin2_fix {f : G ≃g G} {i : Option (Fin 16)} {s : Fin 2}
    (hs : f (pairVertex i 0) = pairVertex i 0)
    (h : f (pairVertex i 1) = pairVertex i s) :
    f (pairVertex i 1) = pairVertex i 1 := by
  by_cases he : s = 0
  · have he' : pairVertex i 1 = pairVertex i 0 := f.injective (by simpa [he,hs] using h)
    have he'' := pairVertex_inj (a₁ := (i,1)) (a₂ := (i,0)) he'
    exact False.elim ((by decide : (1 : Fin 2) ≠ 0) (congrArg Prod.snd he''))
  · have he' : s = 1 := by fin_cases s <;> simp_all
    simpa [he'] using h

theorem determining_upper : Determines G determiningSet := by
  intro f h
  have hp (i : Option (Fin 16)) : f (pairVertex i 0) = pairVertex i 0 :=
    h _ (mem_image.mpr ⟨i,mem_univ i,rfl⟩)
  have hs (i : Fin 16) (j : Fin 4) : f (stem i j) = stem i j := by
    obtain ⟨k,hk⟩ := image_stems f i
    obtain ⟨t,ht⟩ := image_leaf f (hk 3) 0
    have he : leaf i 0 = leaf k t := (hp (some i)).symm.trans ht
    have hik : i = k := (leaf.inj he).1
    simpa [← hik] using hk j
  intro v
  cases v with
  | hub => exact center_fixed f
  | stem i j => exact hs i j
  | direct t =>
      fin_cases t
      · exact hp none
      · obtain ⟨s,h⟩ := image_direct f 1
        exact fin2_fix (hp none) h
  | leaf i t =>
      fin_cases t
      · exact hp (some i)
      · obtain ⟨s,h⟩ := image_leaf f (hs i 3) 1
        exact fin2_fix (hp (some i)) h

theorem pair_colors (c : V → Fin 2) (hc : Distinguishes G c) (i : Option (Fin 16)) :
    c (pairVertex i 0) ≠ c (pairVertex i 1) := by
  intro h
  have hf (v : V) : c (leafFlip i v) = c v := by
    have hp (j : Option (Fin 16)) (t : Fin 2) : c (leafFlip i (pairVertex j t)) = c (pairVertex j t) := by
      by_cases he : i = j
      · subst j
        rw [flip_same]
        fin_cases t <;> simp [h]
      · rw [flip_ne he]
    cases v with
    | hub => rw [flip_hub]
    | stem j k => rw [flip_stem]
    | direct t => exact hp none t
    | leaf j t => exact hp (some j) t
  exact flip_nontrivial i (hc _ hf _)

theorem pair_choice (c : V → Fin 2) (hc : Distinguishes G c)
    (i : Option (Fin 16)) (z : Fin 2) : ∃ t : Fin 2, c (pairVertex i t) = z := by
  have h := pair_colors c hc i
  generalize h0 : c (pairVertex i 0) = v₀ at h ⊢
  generalize h1 : c (pairVertex i 1) = v₁ at h ⊢
  fin_cases v₀ <;> fin_cases v₁ <;> fin_cases z <;> simp_all

def word (c : V → Fin 2) (i : Fin 16) : Fin 4 → Fin 2 :=
  fun j => c (stem i j)

theorem words_distinct (c : V → Fin 2) (hc : Distinguishes G c) :
    Function.Injective (word c) := by
  classical
  intro i k h
  let e := Equiv.swap i k
  have hd (j : Fin 16) : ∃ p : Equiv.Perm (Fin 2),
      ∀ t, c (leaf (e j) (p t)) = c (leaf j t) := by
    let C (i : Fin 16) (t : Fin 2) := c (leaf i t)
    have hC (i : Fin 16) : Function.Injective (C i) := by
      intro x y hxy
      have hn : C i 0 ≠ C i 1 := pair_colors c hc (some i)
      fin_cases x <;> fin_cases y
      · rfl
      · exact (hn hxy).elim
      · exact (hn hxy.symm).elim
      · rfl
    have bij (i : Fin 16) : Function.Bijective (C i) :=
      ⟨hC i, Finite.surjective_of_injective (hC i)⟩
    let E (i : Fin 16) : Fin 2 ≃ Fin 2 := Equiv.ofBijective (C i) (bij i)
    refine ⟨(E j).trans (E (e j)).symm, fun t => ?_⟩
    exact (E (e j)).apply_symm_apply ((E j) t)
  let p (j : Fin 16) : Equiv.Perm (Fin 2) := (hd j).choose
  let f := branchIso e (Equiv.refl _) p
  have hf (v : V) : c (f v) = c v := by
    cases v with
    | hub => simp [f]
    | direct t => simp [f]
    | leaf j t => exact (hd j).choose_spec t
    | stem j t =>
        change c (stem (e j) t) = c (stem j t)
        by_cases hi : j = i
        · subst j
          simp only [e,Equiv.swap_apply_left]
          exact (congrFun h t).symm
        · by_cases hk : j = k
          · subst j
            simp only [e,Equiv.swap_apply_right]
            exact congrFun h t
          · have he : e j = j := Equiv.swap_apply_of_ne_of_ne hi hk
            rw [he]
  have he := hc f hf (stem i 0)
  have hs : stem k 0 = stem i 0 := by simpa [f,e] using he
  exact (stem.inj hs).1.symm

end CostCounts

#print axioms CostCounts.determining_lower
#print axioms CostCounts.determining_upper
#print axioms CostCounts.words_distinct
