import Mathlib

namespace CostGraph

open SimpleGraph Finset

inductive V
  | hub
  | direct (t : Fin 2)
  | stem (i : Fin 16) (j : Fin 4)
  | leaf (i : Fin 16) (t : Fin 2)
  deriving DecidableEq, Fintype

open V

def Adj : V → V → Prop
  | V.hub, direct _ => True
  | direct _, V.hub => True
  | V.hub, stem _ j => j = 0
  | stem _ j, V.hub => j = 0
  | stem i j, stem i' j' => i = i' ∧ (j.val + 1 = j'.val ∨ j'.val + 1 = j.val)
  | stem i j, leaf i' _ => i = i' ∧ j = 3
  | leaf i _, stem i' j => i = i' ∧ j = 3
  | _, _ => False

instance adjDecidable : DecidableRel Adj := by
  intro u v
  cases u <;> cases v <;> unfold Adj <;> infer_instance

def G : SimpleGraph V where
  Adj := Adj
  symm := ⟨by intro u v; cases u <;> cases v <;> simp [Adj, eq_comm, or_comm]⟩
  loopless := ⟨by intro v; cases v <;> simp [Adj]⟩

instance graphDecidable : DecidableRel G.Adj := adjDecidable

def level : V → ℕ
  | hub => 0
  | direct _ => 1
  | stem _ j => j.val + 1
  | leaf _ _ => 5

def degrees : V → ℕ
  | hub => 18
  | direct _ => 1
  | stem _ j => if j = 3 then 3 else 2
  | leaf _ _ => 1

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem degree_spec (v : V) : G.degree v = degrees v := by
  have h : ∀ v : V, G.degree v = degrees v := by decide
  exact h v

theorem center_fixed (f : G ≃g G) : f V.hub = V.hub := by
  have h := f.degree_eq V.hub
  rw [degree_spec, degree_spec] at h
  generalize f V.hub = v at h ⊢
  cases v <;> simp [degrees] at h ⊢
  split at h <;> omega

theorem level_edge {u v : V} (h : G.Adj u v) :
    level u ≤ level v + 1 ∧ level v ≤ level u + 1 := by
  cases u <;> cases v <;> simp [G, Adj] at h <;> simp [level] <;> omega

theorem walk_level {u v : V} (p : G.Walk u v) : level v ≤ level u + p.length := by
  induction p with
  | nil => simp
  | @cons u w v h p ih =>
      have hw := (level_edge h).2
      simp only [Walk.length_cons]
      omega

private theorem stem_distance (i : Fin 16) (j : Fin 4) :
    ∃ p : G.Walk V.hub (stem i j), p.length = j.val + 1 := by
  let p0 : G.Walk V.hub (stem i 0) := .cons (v := stem i 0) rfl .nil
  let p1 : G.Walk V.hub (stem i 1) := p0.append (.cons (v := stem i 1) ⟨rfl,Or.inl rfl⟩ .nil)
  let p2 : G.Walk V.hub (stem i 2) := p1.append (.cons (v := stem i 2) ⟨rfl,Or.inl rfl⟩ .nil)
  let p3 : G.Walk V.hub (stem i 3) := p2.append (.cons (v := stem i 3) ⟨rfl,Or.inl rfl⟩ .nil)
  fin_cases j
  · exact ⟨p0, by rfl⟩
  · exact ⟨p1, by rfl⟩
  · exact ⟨p2, by rfl⟩
  · exact ⟨p3, by rfl⟩

theorem distance_level (v : V) : ∃ p : G.Walk V.hub v, p.length = level v := by
  cases v with
  | hub => exact ⟨.nil,rfl⟩
  | direct t => exact ⟨.cons (v := direct t) trivial .nil,rfl⟩
  | stem i j => exact stem_distance i j
  | leaf i t =>
      obtain ⟨p,hp⟩ := stem_distance i 3
      let q : G.Walk (stem i 3) (leaf i t) := .cons (v := leaf i t) ⟨rfl,rfl⟩ .nil
      have hq : q.length = 1 := rfl
      exact ⟨p.append q, by rw [Walk.length_append, hp, hq]; rfl⟩

theorem connected : G.Connected := by
  refine { preconnected := ?_, nonempty := ⟨V.hub⟩ }
  intro u v
  exact (distance_level u).choose.reachable.symm.trans (distance_level v).choose.reachable

theorem vertex_count : Fintype.card V = 99 := by decide

theorem tree : G.IsTree := by
  classical
  have hs : (∑ v, G.degree v) = 196 := by
    simp_rw [degree_spec]
    have he : (∑ v : V, degrees v) = 196 := by decide
    exact he
  have he := G.sum_degrees_eq_twice_card_edges
  rw [hs] at he
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨connected,?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← G.edgeFinset_card, vertex_count]
  omega

theorem level_fixed (f : G ≃g G) (v : V) : level (f v) = level v := by
  have lower (f : G ≃g G) (v : V) : level (f v) ≤ level v := by
    obtain ⟨p,hp⟩ := distance_level v
    have h := walk_level (p.map f.toHom)
    simpa [center_fixed f, hp, level] using h
  have h₁ := lower f v
  have h₂ := lower f.symm (f v)
  have hf : f.symm (f v) = v := f.toEquiv.symm_apply_apply v
  rw [hf] at h₂
  exact le_antisymm h₁ h₂

theorem image_stem (f : G ≃g G) (i : Fin 16) (j : Fin 4) :
    ∃ k, f (stem i j) = stem k j := by
  have hl := level_fixed f (stem i j)
  have hd := f.degree_eq (stem i j)
  rw [degree_spec, degree_spec] at hd
  generalize f (stem i j) = v at hl hd ⊢
  cases v with
  | hub => simp [level] at hl
  | direct t =>
      simp [degrees] at hd
      split at hd <;> omega
  | stem k j' =>
      have he : j' = j := by apply Fin.ext; simp [level] at hl; omega
      exact ⟨k,by rw [he]⟩
  | leaf k t =>
      simp [degrees] at hd
      split at hd <;> omega

theorem image_stems (f : G ≃g G) (i : Fin 16) :
    ∃ k, ∀ j, f (stem i j) = stem k j := by
  obtain ⟨k,hk⟩ := image_stem f i 0
  refine ⟨k,?_⟩
  have next (j j' : Fin 4) (hstep : j.val + 1 = j'.val)
      (hj : f (stem i j) = stem k j) : f (stem i j') = stem k j' := by
    obtain ⟨s,hs⟩ := image_stem f i j'
    have ha : G.Adj (stem i j) (stem i j') := ⟨rfl,Or.inl hstep⟩
    have hm := f.map_adj_iff.mpr ha
    rw [hj,hs] at hm
    have he : k = s := hm.1
    simpa [he] using hs
  have h1 := next 0 1 (by decide) hk
  have h2 := next 1 2 (by decide) h1
  have h3 := next 2 3 (by decide) h2
  intro j
  fin_cases j
  · exact hk
  · exact h1
  · exact h2
  · exact h3

theorem image_direct (f : G ≃g G) (t : Fin 2) : ∃ s, f (direct t) = direct s := by
  have hl := level_fixed f (direct t)
  have hd := f.degree_eq (direct t)
  rw [degree_spec, degree_spec] at hd
  generalize f (direct t) = v at hl hd ⊢
  cases v with
  | hub => simp [level] at hl
  | direct s => exact ⟨s,rfl⟩
  | stem i j => simp [degrees] at hd; split at hd <;> omega
  | leaf i s => simp [level] at hl

theorem image_leaf (f : G ≃g G) {i k : Fin 16} (hstem : f (stem i 3) = stem k 3)
    (t : Fin 2) : ∃ s, f (leaf i t) = leaf k s := by
  have hl := level_fixed f (leaf i t)
  have ha := f.map_adj_iff.mpr (show G.Adj (stem i 3) (leaf i t) from ⟨rfl,rfl⟩)
  rw [hstem] at ha
  generalize f (leaf i t) = v at hl ha ⊢
  cases v with
  | hub => simp [level] at hl
  | direct s => simp [level] at hl
  | stem l j => simp [level] at hl; omega
  | leaf l s =>
      have he : k = l := ha.1
      exact ⟨s,by rw [he]⟩

end CostGraph

#print axioms CostGraph.image_stems
#print axioms CostGraph.image_leaf
