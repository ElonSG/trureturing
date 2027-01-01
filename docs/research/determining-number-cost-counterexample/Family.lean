import CostFamilyWords

namespace CostTrees
open SimpleGraph Finset

inductive V (r : ℕ)
  | hub
  | direct (t : Fin 2)
  | stem (i : Fin (2^(r+1))) (j : Fin (r+1))
  | leaf (i : Fin (2^(r+1))) (t : Fin 2)
  deriving DecidableEq, Fintype

open V
variable {r : ℕ}

def Adj : V r → V r → Prop
  | V.hub, direct _ => True
  | direct _, V.hub => True
  | V.hub, stem _ j => j = 0
  | stem _ j, V.hub => j = 0
  | stem i j, stem i' j' => i = i' ∧ (j.val + 1 = j'.val ∨ j'.val + 1 = j.val)
  | stem i j, leaf i' _ => i = i' ∧ j = Fin.last r
  | leaf i _, stem i' j => i = i' ∧ j = Fin.last r
  | _, _ => False

instance adjDecidable : DecidableRel (@Adj r) := by
  intro u v
  cases u <;> cases v <;> unfold Adj <;> infer_instance

def G (r : ℕ) : SimpleGraph (V r) where
  Adj := Adj
  symm := ⟨by intro u v; cases u <;> cases v <;> simp [Adj, eq_comm, or_comm]⟩
  loopless := ⟨by intro v; cases v <;> simp [Adj]⟩

instance graphDecidable : DecidableRel (G r).Adj := adjDecidable
private def renameVertices (e : Equiv.Perm (Fin (2^(r+1)))) (d : Equiv.Perm (Fin 2))
    (p : Fin (2^(r+1)) → Equiv.Perm (Fin 2)) : (V r) → (V r)
  | hub => hub
  | direct t => direct (d t)
  | stem i j => stem (e i) j
  | leaf i t => leaf (e i) (p i t)

/-- Permuting branches and independently swapping their terminal leaves
preserves precisely the edges of the constructed graph. -/
def branchIso (e : Equiv.Perm (Fin (2^(r+1)))) (d : Equiv.Perm (Fin 2))
    (p : Fin (2^(r+1)) → Equiv.Perm (Fin 2)) : (G r) ≃g (G r) where
  toEquiv := {
    toFun := renameVertices e d p
    invFun := renameVertices e.symm d.symm (fun i => (p (e.symm i)).symm)
    left_inv := by intro x; cases x <;> simp [renameVertices]
    right_inv := by intro x; cases x <;> simp [renameVertices] }
  map_rel_iff' := by
    intro u v
    change (G r).Adj (renameVertices e d p u) (renameVertices e d p v) ↔ (G r).Adj u v
    cases u <;> cases v <;> simp [renameVertices, G, Adj]

@[simp] theorem iso_hub (e : Equiv.Perm (Fin (2^(r+1)))) (d : Equiv.Perm (Fin 2))
    (p : Fin (2^(r+1)) → Equiv.Perm (Fin 2)) : branchIso e d p hub = hub := rfl

@[simp] theorem iso_direct (e : Equiv.Perm (Fin (2^(r+1)))) (d : Equiv.Perm (Fin 2))
    (p : Fin (2^(r+1)) → Equiv.Perm (Fin 2)) (t : Fin 2) :
    branchIso e d p (direct t) = direct (d t) := rfl

@[simp] theorem iso_stem (e : Equiv.Perm (Fin (2^(r+1)))) (d : Equiv.Perm (Fin 2))
    (p : Fin (2^(r+1)) → Equiv.Perm (Fin 2)) (i : Fin (2^(r+1))) (j : Fin (r+1)) :
    branchIso e d p (stem i j) = stem (e i) j := rfl

@[simp] theorem iso_leaf (e : Equiv.Perm (Fin (2^(r+1)))) (d : Equiv.Perm (Fin 2))
    (p : Fin (2^(r+1)) → Equiv.Perm (Fin 2)) (i : Fin (2^(r+1))) (t : Fin 2) :
    branchIso e d p (leaf i t) = leaf (e i) (p i t) := rfl

def leafFlip (i : Option (Fin (2^(r+1)))) : (G r) ≃g (G r) :=
  branchIso (Equiv.refl _)
    (if i = none then Equiv.swap 0 1 else Equiv.refl _)
    (fun k => if i = some k then Equiv.swap 0 1 else Equiv.refl _)

def pairVertex (i : Option (Fin (2^(r+1)))) (t : Fin 2) : (V r) :=
  match i with
  | none => direct t
  | some k => leaf k t

theorem pairVertex_inj : Function.Injective (fun p : Option (Fin (2^(r+1))) × Fin 2 =>
    pairVertex p.1 p.2) := by
  rintro ⟨i,c⟩ ⟨j,d⟩
  cases i <;> cases j <;> simp [pairVertex]

theorem flip_same (i : Option (Fin (2^(r+1)))) (t : Fin 2) :
    leafFlip i (pairVertex i t) = pairVertex i (Equiv.swap 0 1 t) := by
  cases i <;> simp [pairVertex, leafFlip]

theorem flip_ne {i j : Option (Fin (2^(r+1)))} (h : i ≠ j) (t : Fin 2) :
    leafFlip i (pairVertex j t) = pairVertex j t := by
  cases i <;> cases j <;> simp_all [pairVertex, leafFlip]

theorem flip_hub (i : Option (Fin (2^(r+1)))) : leafFlip i hub = hub := by simp [leafFlip]

theorem flip_stem (i : Option (Fin (2^(r+1)))) (j : Fin (2^(r+1))) (k : Fin (r+1)) :
    leafFlip i (stem j k) = stem j k := by simp [leafFlip]

def Determines {W : Type*} (H : SimpleGraph W) (S : Finset W) : Prop :=
  ∀ f : H ≃g H, (∀ v ∈ S, f v = v) → ∀ v, f v = v

def Distinguishes {W : Type*} (H : SimpleGraph W) (c : W → Fin 2) : Prop :=
  ∀ f : H ≃g H, (∀ v, c (f v) = c v) → ∀ v, f v = v

theorem flip_nontrivial (i : Option (Fin (2^(r+1)))) :
    leafFlip i (pairVertex i 0) ≠ pairVertex i 0 := by
  rw [flip_same, Equiv.swap_apply_left]
  intro h
  have he := pairVertex_inj (show pairVertex (i,1).1 (i,1).2 =
    pairVertex (i,0).1 (i,0).2 from h)
  exact (by decide : (1 : Fin 2) ≠ 0) (congrArg Prod.snd he)

theorem determining_lower (S : Finset (V r)) (hS : Determines (G r) S) : 2^(r+1)+1 ≤ S.card := by
  classical
  have hit (i : Option (Fin (2^(r+1)))) : ∃ t : Fin 2, pairVertex i t ∈ S := by
    by_contra! h
    have fixed (v : (V r)) (hv : v ∈ S) : leafFlip i v = v := by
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
  let f (i : Option (Fin (2^(r+1)))) : S := ⟨pairVertex i (hit i).choose,(hit i).choose_spec⟩
  have hf : Function.Injective f := by
    intro i j h
    have he := congrArg Subtype.val h
    exact congrArg Prod.fst (pairVertex_inj
      (a₁ := (i,(hit i).choose)) (a₂ := (j,(hit j).choose)) he)
  have hc := Fintype.card_le_of_injective f hf
  simpa using hc

theorem pair_colors (c : (V r) → Fin 2) (hc : Distinguishes (G r) c) (i : Option (Fin (2^(r+1)))) :
    c (pairVertex i 0) ≠ c (pairVertex i 1) := by
  intro h
  have hf (v : (V r)) : c (leafFlip i v) = c v := by
    have hp (j : Option (Fin (2^(r+1)))) (t : Fin 2) : c (leafFlip i (pairVertex j t)) = c (pairVertex j t) := by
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

theorem pair_choice (c : (V r) → Fin 2) (hc : Distinguishes (G r) c)
    (i : Option (Fin (2^(r+1)))) (z : Fin 2) : ∃ t : Fin 2, c (pairVertex i t) = z := by
  have h := pair_colors c hc i
  generalize h0 : c (pairVertex i 0) = v₀ at h ⊢
  generalize h1 : c (pairVertex i 1) = v₁ at h ⊢
  fin_cases v₀ <;> fin_cases v₁ <;> fin_cases z <;> simp_all

def word (c : (V r) → Fin 2) (i : Fin (2^(r+1))) : Fin (r+1) → Fin 2 :=
  fun j => c (stem i j)

theorem words_distinct (c : (V r) → Fin 2) (hc : Distinguishes (G r) c) :
    Function.Injective (word c) := by
  classical
  intro i k h
  let e := Equiv.swap i k
  have hd (j : Fin (2^(r+1))) : ∃ p : Equiv.Perm (Fin 2),
      ∀ t, c (leaf (e j) (p t)) = c (leaf j t) := by
    let C (i : Fin (2^(r+1))) (t : Fin 2) := c (leaf i t)
    have hC (i : Fin (2^(r+1))) : Function.Injective (C i) := by
      intro x y hxy
      have hn : C i 0 ≠ C i 1 := pair_colors c hc (some i)
      fin_cases x <;> fin_cases y
      · rfl
      · exact (hn hxy).elim
      · exact (hn hxy.symm).elim
      · rfl
    have bij (i : Fin (2^(r+1))) : Function.Bijective (C i) :=
      ⟨hC i, Finite.surjective_of_injective (hC i)⟩
    let E (i : Fin (2^(r+1))) : Fin 2 ≃ Fin 2 := Equiv.ofBijective (C i) (bij i)
    refine ⟨(E j).trans (E (e j)).symm, fun t => ?_⟩
    exact (E (e j)).apply_symm_apply ((E j) t)
  let p (j : Fin (2^(r+1))) : Equiv.Perm (Fin 2) := (hd j).choose
  let f := branchIso e (Equiv.refl _) p
  have hf (v : (V r)) : c (f v) = c v := by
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

noncomputable def codes : Fin (2^(r+1)) ≃ (Fin (r+1) → Fin 2) :=
  Fintype.equivOfCardEq (by simp)


def colorClass {W : Type*} [Fintype W] (c : W → Fin 2) (z : Fin 2) : Finset W :=
  univ.filter (fun v => c v = z)

private noncomputable def wordEquiv (c : (V r) → Fin 2) (hc : Distinguishes (G r) c) :
    Fin (2^(r+1)) ≃ (Fin (r+1) → Fin 2) := by
  have hs : Function.Surjective (codes.symm ∘ word c) :=
    Finite.surjective_of_injective (codes.symm.injective.comp (words_distinct c hc))
  refine Equiv.ofBijective (word c) ⟨words_distinct c hc, ?_⟩
  intro y
  obtain ⟨x,hx⟩ := hs (codes.symm y)
  exact ⟨x,codes.symm.injective hx⟩

theorem color_lower (c : (V r) → Fin 2) (hc : Distinguishes (G r) c) (z : Fin 2) :
    2^(r+1)+1+(r+1)*2^r ≤ (colorClass c z).card := by
  classical
  let e := wordEquiv c hc
  let Pair := Option (Fin (2^(r+1)))
  let WordPos := {p : (Fin (r+1) → Fin 2) × Fin (r+1) // p.1 p.2 = z}
  have hit (i : Pair) : ∃ t : Fin 2, c (pairVertex i t) = z :=
    pair_choice c hc i z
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
    CostFamilyWords.occurrences r z] using hcard


theorem center_fixed (f : G r ≃g G r) : f hub = hub := by
  let two : Fin (2^(r+1)) := ⟨1,by have := Nat.one_lt_two_pow (show r+1 ≠ 0 by omega); omega⟩
  let ns : Finset (V r) := {direct 0, direct 1, stem 0 0, stem two 0}
  have hns : ns.card = 4 := by
    have he : two ≠ 0 := by intro h; have hh := congrArg Fin.val h; contradiction
    simp [ns,Ne.symm he]
  have adj (x : V r) (hx : x ∈ ns) : (G r).Adj hub x := by
    simp [ns] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> simp [G,Adj]
  have many (s : Finset (V r)) (h : ∀ x, (G r).Adj (f hub) x → x ∈ s) : 4 ≤ s.card := by
    have hs : ns.image f ⊆ s := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact h _ (f.map_adj_iff.mpr (adj x hx))
    simpa only [card_image_of_injective _ f.injective,hns] using card_le_card hs
  by_contra h
  suffices ∀ v : V r, v ≠ hub → ∃ s : Finset (V r), s.card ≤ 3 ∧
      ∀ x, (G r).Adj v x → x ∈ s by
    obtain ⟨s,hs,h⟩ := this _ h
    have := many s h
    omega
  intro v hv
  cases v with
  | hub => contradiction
  | direct t =>
    exact ⟨{hub}, by simp, by intro x; cases x <;> simp [G,Adj]⟩
  | leaf i t =>
    refine ⟨{stem i (Fin.last r)},by simp,?_⟩
    intro x
    cases x <;> simp [G,Adj,eq_comm]
  | stem i j =>
    let prev : V r := if j.val = 0 then hub else stem i ⟨j.val-1,by omega⟩
    let next : V r := stem i ⟨min r (j.val+1),by omega⟩
    let s : Finset (V r) :=
      if j = Fin.last r then {prev, leaf i 0, leaf i 1} else {prev,next}
    refine ⟨s,?_,?_⟩
    · unfold s
      split
      · exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
      · exact (card_insert_le _ _).trans (by simp)
    intro x hx
    have hp : prev ∈ s := by unfold s; split <;> simp
    cases x with
    | hub =>
      change j = 0 at hx
      simpa [prev,hx] using hp
    | direct t => contradiction
    | leaf k t =>
      obtain ⟨rfl,he⟩ := (show i = k ∧ j = Fin.last r from hx)
      fin_cases t <;> simp [s,he]
    | stem k l =>
      obtain ⟨rfl,he⟩ := (show i = k ∧ (j.val + 1 = l.val ∨ l.val + 1 = j.val) from hx)
      rcases he with he|he
      · have hn : j ≠ Fin.last r := by simp [Fin.ext_iff]; omega
        have hl : l = ⟨min r (j.val+1),by omega⟩ := by apply Fin.ext; simp; omega
        simp [s,hn,next,hl]
      · have hn : j.val ≠ 0 := by omega
        have hl : l = ⟨j.val-1,by omega⟩ := by apply Fin.ext; simp; omega
        simpa [prev,hn,hl] using hp

def level : V r → ℕ
  | hub => 0
  | direct _ => 1
  | stem _ j => j.val+1
  | leaf _ _ => r+2
theorem level_edge {u v : V r} (h : (G r).Adj u v) :
    level u ≤ level v + 1 ∧ level v ≤ level u + 1 := by
  have hlast : (Fin.last r).val = r := rfl
  cases u <;> cases v <;> simp [G,Adj] at h <;> simp [level] <;> omega

theorem walk_level {u v : V r} (p : (G r).Walk u v) : level v ≤ level u + p.length := by
  induction p with
  | nil => simp
  | @cons u w v h p ih =>
      have hw := (level_edge h).2
      simp only [Walk.length_cons]
      omega

private theorem stem_distance (i : Fin (2^(r+1))) (j : Fin (r+1)) :
    ∃ p : (G r).Walk V.hub (stem i j), p.length = j.val + 1 := by
  induction j using Fin.induction with
  | zero => exact ⟨.cons (v := stem i 0) rfl .nil,rfl⟩
  | succ j ih =>
    obtain ⟨p,hp⟩ := ih
    let q : (G r).Walk (stem i j.castSucc) (stem i j.succ) :=
      .cons (v := stem i j.succ) ⟨rfl,Or.inl rfl⟩ .nil
    have hq : q.length = 1 := rfl
    exact ⟨p.append q, by rw [Walk.length_append,hp,hq]; rfl⟩
theorem distance_level (v : (V r)) : ∃ p : (G r).Walk V.hub v, p.length = level v := by
  cases v with
  | hub => exact ⟨.nil,rfl⟩
  | direct t => exact ⟨.cons (v := direct t) trivial .nil,rfl⟩
  | stem i j => exact stem_distance i j
  | leaf i t =>
      obtain ⟨p,hp⟩ := stem_distance i (Fin.last r)
      let q : (G r).Walk (stem i (Fin.last r)) (leaf i t) := .cons (v := leaf i t) ⟨rfl,rfl⟩ .nil
      have hq : q.length = 1 := rfl
      exact ⟨p.append q, by rw [Walk.length_append, hp, hq]; rfl⟩

theorem connected : (G r).Connected := by
  refine { preconnected := ?_, nonempty := ⟨V.hub⟩ }
  intro u v
  exact (distance_level u).choose.reachable.symm.trans (distance_level v).choose.reachable

theorem level_fixed (f : (G r) ≃g (G r)) (v : (V r)) : level (f v) = level v := by
  have lower (f : (G r) ≃g (G r)) (v : (V r)) : level (f v) ≤ level v := by
    obtain ⟨p,hp⟩ := distance_level v
    have h := walk_level (p.map f.toHom)
    simpa [center_fixed f, hp, level] using h
  have h₁ := lower f v
  have h₂ := lower f.symm (f v)
  have hf : f.symm (f v) = v := f.toEquiv.symm_apply_apply v
  rw [hf] at h₂
  exact le_antisymm h₁ h₂


theorem image_leaf (f : (G r) ≃g (G r)) (i : Fin (2^(r+1))) (t : Fin 2) :
    ∃ l s, f (leaf i t) = leaf l s := by
  have hl := level_fixed f (leaf i t)
  generalize f (leaf i t) = v at hl ⊢
  cases v <;> simp [level] at hl ⊢; omega

theorem stems_from_leaf (f : (G r) ≃g (G r)) {i l : Fin (2^(r+1))} {t s : Fin 2}
    (h : f (leaf i t) = leaf l s) (j : Fin (r+1)) : f (stem i j) = stem l j := by
  induction j using Fin.reverseInduction with
  | last =>
    have ha := f.map_adj_iff.mpr (show (G r).Adj (leaf i t) (stem i (Fin.last r)) from ⟨rfl,rfl⟩)
    rw [h] at ha
    generalize f (stem i (Fin.last r)) = v at ha ⊢
    cases v <;> simp [G,Adj] at ha ⊢
    exact ⟨ha.1.symm, ha.2⟩
  | cast j ih =>
    have ha := f.map_adj_iff.mpr
      (show (G r).Adj (stem i j.succ) (stem i j.castSucc) from ⟨rfl, Or.inr rfl⟩)
    rw [ih] at ha
    have hl := level_fixed f (stem i j.castSucc)
    generalize f (stem i j.castSucc) = v at ha hl ⊢
    cases v <;> simp [G,Adj,level] at ha hl ⊢
    have hcast : j.castSucc.val = j.val := rfl
    all_goals omega

theorem image_stems (f : (G r) ≃g (G r)) (i : Fin (2^(r+1))) :
    ∃ l, ∀ j, f (stem i j) = stem l j := by
  obtain ⟨l,_,h⟩ := image_leaf f i 0
  exact ⟨l,stems_from_leaf f h⟩

theorem image_direct (f : (G r) ≃g (G r)) (t : Fin 2) : ∃ s, f (direct t) = direct s := by
  have hl := level_fixed f (direct t)
  generalize he : f (direct t) = v at hl ⊢
  cases v with
  | hub => simp [level] at hl
  | direct s => exact ⟨s,rfl⟩
  | stem i j =>
    obtain ⟨l,h⟩ := image_stems f.symm i
    have hh := h j
    rw [← he] at hh
    have h' : f.symm (f (direct t)) = direct t := f.toEquiv.symm_apply_apply _
    rw [h'] at hh
    contradiction
  | leaf i s => simp [level] at hl

theorem leaf_above (f : (G r) ≃g (G r)) {i l : Fin (2^(r+1))}
    (hs : f (stem i (Fin.last r)) = stem l (Fin.last r))
    (t : Fin 2) : ∃ s, f (leaf i t) = leaf l s := by
  obtain ⟨m,s,h⟩ := image_leaf f i t
  have e := (stem.inj (hs.symm.trans (stems_from_leaf f h (Fin.last r)))).1
  exact ⟨s,by rw [e,h]⟩

theorem vertex_count : Fintype.card (V r) = 3+(r+1+2)*2^(r+1) := by
  let e : V r ≃ (Unit ⊕ Fin 2 ⊕ (Fin (2^(r+1)) × Fin (r+1)) ⊕ (Fin (2^(r+1)) × Fin 2)) :=
    { toFun := fun v => match v with
      | hub => .inl ()
      | direct t => .inr (.inl t)
      | stem i j => .inr (.inr (.inl (i,j)))
      | leaf i t => .inr (.inr (.inr (i,t)))
      invFun := fun v => match v with
      | .inl _ => hub
      | .inr (.inl t) => direct t
      | .inr (.inr (.inl (i,j))) => stem i j
      | .inr (.inr (.inr (i,t))) => leaf i t
      left_inv := by intro v; cases v <;> rfl
      right_inv := by rintro (_|t|⟨i,j⟩|⟨i,t⟩) <;> rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_sum,Fintype.card_unit,Fintype.card_prod,Fintype.card_fin]
  ring
def determiningSet : Finset (V r) := univ.image (fun i : Option (Fin (2^(r+1))) => pairVertex i 0)

theorem determining_card : (determiningSet (r:=r)).card = 2^(r+1)+1 := by
  have hf : Function.Injective (fun i : Option (Fin (2^(r+1))) => pairVertex i 0) := by
    intro i j h
    exact congrArg Prod.fst (pairVertex_inj (a₁ := (i,0)) (a₂ := (j,0)) h)
  rw [determiningSet, card_image_of_injective _ hf]
  simp

private theorem fin2_fix {f : (G r) ≃g (G r)} {i : Option (Fin (2^(r+1)))} {s : Fin 2}
    (hs : f (pairVertex i 0) = pairVertex i 0)
    (h : f (pairVertex i 1) = pairVertex i s) :
    f (pairVertex i 1) = pairVertex i 1 := by
  by_cases he : s = 0
  · have he' : pairVertex i 1 = pairVertex i 0 := f.injective (by simpa [he,hs] using h)
    have he'' := pairVertex_inj (a₁ := (i,1)) (a₂ := (i,0)) he'
    exact False.elim ((by decide : (1 : Fin 2) ≠ 0) (congrArg Prod.snd he''))
  · have he' : s = 1 := by fin_cases s <;> simp_all
    simpa [he'] using h

theorem determining_upper : Determines (G r) determiningSet := by
  intro f h
  have hp (i : Option (Fin (2^(r+1)))) : f (pairVertex i 0) = pairVertex i 0 :=
    h _ (mem_image.mpr ⟨i,mem_univ i,rfl⟩)
  have hs (i : Fin (2^(r+1))) (j : Fin (r+1)) : f (stem i j) = stem i j := by
    obtain ⟨k,hk⟩ := image_stems f i
    obtain ⟨t,ht⟩ := leaf_above f (hk (Fin.last r)) 0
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
      · obtain ⟨s,h⟩ := leaf_above f (hs i (Fin.last r)) 1
        exact fin2_fix (hp (some i)) h
noncomputable def coloring : (V r) → Fin 2
  | hub => 0
  | direct t => t
  | stem i j => codes i j
  | leaf _ t => t

theorem coloring_distinguishes : Distinguishes (G r) coloring := by
  intro f hf
  have hs (i : Fin (2^(r+1))) (j : Fin (r+1)) : f (stem i j) = stem i j := by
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
      obtain ⟨s,h⟩ := leaf_above f (hs i (Fin.last r)) t
      have h' := hf (leaf i t)
      rw [h] at h'
      change s = t at h'
      simpa [h'] using h
theorem determining_exact :
    IsLeast {m : ℕ | ∃ S : Finset (V r), Determines (G r) S ∧ S.card = m} (2^(r+1)+1) :=
  ⟨⟨determiningSet, determining_upper, determining_card⟩,
    fun _ ⟨S,hS,hm⟩ => hm ▸ determining_lower S hS⟩

theorem cost_exact :
    IsLeast {m : ℕ | ∃ (c : (V r) → Fin 2) (z : Fin 2),
      Distinguishes (G r) c ∧ (colorClass c z).card = m} ((2^(r+1)+1)+(r+1)*2^r) := by
  have h0 := color_lower (coloring (r:=r)) coloring_distinguishes 0
  have h1 := color_lower (coloring (r:=r)) coloring_distinguishes 1
  have hn (v : (V r)) : (¬coloring v = 0) ↔ coloring v = 1 :=
    (by decide : ∀ t : Fin 2, (¬t = 0) ↔ t = 1) (coloring v)
  have he : (univ.filter (fun v : (V r) => ¬coloring v = 0)) = colorClass coloring 1 := by
    ext v
    simp [colorClass, hn v]
  have hs := card_filter_add_card_filter_not (s := (univ : Finset (V r)))
    (fun v => coloring v = 0)
  rw [he, card_univ, vertex_count] at hs
  change (colorClass coloring 0).card + (colorClass coloring 1).card = (3+(r+1+2)*2^(r+1)) at hs
  have hpow : 3+(r+1+2)*2^(r+1) = 2*(2^(r+1)+1+(r+1)*2^r)+1 := by rw [pow_succ]; ring
  refine ⟨?_,fun _ ⟨c,z,hc,hm⟩ => hm ▸ color_lower c hc z⟩
  by_cases h : (colorClass (coloring (r:=r)) 0).card = ((2^(r+1)+1)+(r+1)*2^r)
  · exact ⟨coloring,0,coloring_distinguishes,h⟩
  · exact ⟨coloring,1,coloring_distinguishes,by omega⟩


def parent : V r → V r
  | hub => hub
  | direct _ => hub
  | stem i j => if j = 0 then hub else stem i ⟨j.val-1,by omega⟩
  | leaf i _ => stem i (Fin.last r)

theorem edge_parent {u v : V r} (ha : (G r).Adj u v) :
    (u ≠ hub ∧ parent u = v) ∨ (v ≠ hub ∧ parent v = u) := by
  cases u <;> cases v <;> simp [G,Adj,parent] at ha ⊢
  all_goals simp [ha]
  all_goals
    obtain ⟨rfl,ha⟩ := ha
    rcases ha with h|h
    · right
      split
      · rename_i hz; rw [hz] at h; simp at h
      · exact congrArg _ (Fin.ext (by simp;omega))
    · left
      split
      · rename_i hz; rw [hz] at h; simp at h
      · exact congrArg _ (Fin.ext (by simp;omega))

theorem tree : (G r).IsTree := by
  classical
  apply isTree_iff_connected_and_card.mpr
  refine ⟨connected, le_antisymm ?_ connected.card_vert_le_card_edgeSet_add_one⟩
  let s := (univ : Finset (V r)).erase hub
  have hs : (G r).edgeFinset ⊆ s.image (fun v => s(v,parent v)) := by
    intro e h
    obtain ⟨⟨x,y⟩,rfl⟩ := Sym2.mk_surjective e
    have ha : (G r).Adj x y := by simpa using h
    rcases edge_parent ha with ⟨hx,he⟩|⟨hy,he⟩
    · exact mem_image.mpr ⟨x,by simp [s,hx],by rw [he];rfl⟩
    · exact mem_image.mpr ⟨y,by simp [s,hy],by rw [he];exact Sym2.eq_swap⟩
  have hcard := (card_le_card hs).trans card_image_le
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,← (G r).edgeFinset_card]
  have he : s.card + 1 = Fintype.card (V r) := by
    rw [← card_univ]
    exact card_erase_add_one (mem_univ _)
  exact Nat.succ_le_succ hcard |>.trans he.le

#print axioms determining_exact
#print axioms cost_exact
#print axioms tree

theorem family (k : ℕ) (hk : 1 ≤ k) :
    ∃ (W : Type) (inst : Fintype W) (T : SimpleGraph W), letI := inst; T.IsTree ∧
      Fintype.card W = 3+(k+2)*2^k ∧
      IsLeast {m : ℕ | ∃ S : Finset W, Determines T S ∧ S.card = m} (2^k+1) ∧
      IsLeast {m : ℕ | ∃ (c : W → Fin 2) (z : Fin 2),
        Distinguishes T c ∧ (colorClass c z).card = m} (2^k+1+k*2^(k-1)) := by
  cases k with
  | zero => omega
  | succ r => exact ⟨V r,inferInstance,G r,tree,vertex_count,determining_exact,cost_exact⟩

#print axioms family
end CostTrees
