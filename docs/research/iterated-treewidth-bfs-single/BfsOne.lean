import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Tactic.FinCases

open SimpleGraph

/-- All edges that enter s from outside have the same outside endpoint h. -/
def hasCommonEntry {V : Type} (G : SimpleGraph V) (s : Set V) (h : V) : Prop :=
  ∀ ⦃u v⦄, G.Adj u v → u ∉ s → v ∈ s → u = h

private theorem entry_mem_walk {V : Type} {G : SimpleGraph V} {s : Set V} {h : V}
    (hgate : hasCommonEntry G s h) {u v : V} (p : G.Walk u v)
    (hu : u ∉ s) (hv : v ∈ s) : h ∈ p.support := by
  classical
  induction p with
  | nil => exact (hu hv).elim
  | @cons u w v huw p ih =>
    by_cases hw : w ∈ s
    · rw [← hgate huw hu hw]
      exact Walk.start_mem_support _
    · exact List.mem_cons_of_mem _ (ih hw hv)

/-- If all walks between two vertices meet h, the distances to h add. -/
theorem distance_add_of_common_visit {V : Type} {G : SimpleGraph V} {u h v : V}
    (hconn : G.Connected) (hvisit : ∀ p : G.Walk u v, h ∈ p.support) :
    G.dist u v = G.dist u h + G.dist h v := by
  classical
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  have hh := hvisit p
  have h1 := G.dist_le (p.takeUntil h hh)
  have h2 := G.dist_le (p.dropUntil h hh)
  have hlen := congrArg Walk.length (p.take_spec hh)
  rw [Walk.length_append, hp] at hlen
  exact le_antisymm (hconn.dist_triangle (v := h)) (by omega)

/-- For all vertices in a block with a common entry, the distance to an
outside vertex is the distance from that entry with one fixed offset. -/
theorem distance_add_of_common_entry {V : Type} {G : SimpleGraph V} {s : Set V}
    {u h v : V} (hconn : G.Connected) (hgate : hasCommonEntry G s h)
    (hu : u ∉ s) (hv : v ∈ s) :
    G.dist u v = G.dist u h + G.dist h v :=
  distance_add_of_common_visit hconn (fun p => entry_mem_walk hgate p hu hv)

theorem spine_split_has_many {A : Type} [LinearOrder A] {q : ℕ} (s : Finset A) (x : A)
    (hs : 2*q+1 ≤ s.card) :
    q ≤ (s.filter (· < x)).card ∨ q ≤ (s.filter (x < ·)).card := by
  classical
  let a := s.filter (· < x)
  let b := s.filter (x < ·)
  let c := s.filter (· = x)
  have hsplit : a ∪ b ∪ c = s := by
    ext i
    simp only [a, b, c, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨hi, _⟩ | ⟨hi, _⟩) | ⟨hi, _⟩) <;> exact hi
    · intro hi
      rcases lt_trichotomy i x with h | h | h
      · exact Or.inl (Or.inl ⟨hi, h⟩)
      · exact Or.inr ⟨hi, h⟩
      · exact Or.inl (Or.inr ⟨hi, h⟩)
  have hsmall : c.card ≤ 1 := by
    have hsub : c ⊆ {x} := by intro i hi; exact Finset.mem_singleton.mpr (Finset.mem_filter.mp hi).2
    simpa using Finset.card_le_card hsub
  have hcard : s.card ≤ a.card + b.card + c.card := by
    rw [← hsplit]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  change q ≤ a.card ∨ q ≤ b.card
  omega


/-- When a whole connected induced piece lies in one BFS layer and all
its external neighbors lie in earlier layers, it is a component of the
ambient single-layer window beginning at that layer. -/
theorem isolated_in_one_layer_window {V : Type} {G : SimpleGraph V}
    {s : Set V} {root : V} {L : ℕ}
    (hd : ∀ v ∈ s, G.dist root v = L)
    (hboundary : ∀ ⦃u v⦄, G.Adj u v → u ∈ s → v ∉ s → G.dist root v < L)
    (hconn : (G.induce s).Connected) :
    ∃ C : (G.induce {v | G.dist root v = L}).ConnectedComponent,
      Nonempty ((G.induce s) ≃g C.toSimpleGraph) := by
  classical
  let window : Set V := {v | G.dist root v = L}
  let W := G.induce window
  let embed : G.induce s ↪g W :=
    G.induceHomOfLE (fun v hv => hd v hv)
  obtain ⟨u⟩ := hconn.nonempty
  let C := W.connectedComponentMk (embed u)
  have hstay {a b : window} (p : W.Walk a b) (ha : a.val ∈ s) : b.val ∈ s := by
    induction p with
    | nil => exact ha
    | @cons a c b hac p ih =>
      apply ih
      by_contra h
      have hlt := hboundary (show G.Adj a.val c.val from hac) ha h
      have hw := c.property
      change G.dist root c.val = L at hw
      omega
  have hmem (a : s) : embed a ∈ C := by
    change W.connectedComponentMk (embed a) = W.connectedComponentMk (embed u)
    exact ConnectedComponent.sound ((hconn a u).map embed.toHom)
  have hback (a : C) : a.val.val ∈ s := by
    have heq : W.connectedComponentMk a.val = W.connectedComponentMk (embed u) := a.property
    obtain ⟨p⟩ := (ConnectedComponent.exact heq).symm
    exact hstay p u.property
  exact ⟨C, ⟨{
    toFun := fun a => ⟨embed a, hmem a⟩
    invFun := fun a => ⟨a.val.val, hback a⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
    map_rel_iff' := Iff.rfl
  }⟩⟩

/-- Starred BFS certificates with single layers, following §1.2. -/
inductive BfsOneStarLE : {V : Type} → SimpleGraph V → ℕ → Prop
  | complete {V : Type} {G : SimpleGraph V} {d : ℕ}
      (h : G = ⊤) : BfsOneStarLE G d
  | components {V : Type} {G : SimpleGraph V} {d : ℕ}
      (h : ¬ G.Connected) (sub : ∀ C : G.ConnectedComponent, BfsOneStarLE C.toSimpleGraph d) :
      BfsOneStarLE G d
  | delete {V : Type} {G : SimpleGraph V} {d : ℕ}
      (hc : G.Connected) (hn : G ≠ ⊤) (v : V)
      (sub : BfsOneStarLE (G.induce ({v}ᶜ : Set V)) d) : BfsOneStarLE G (d+1)
  | windows {V : Type} {G : SimpleGraph V} {d : ℕ}
      (hc : G.Connected) (hn : G ≠ ⊤) (v : V)
      (proper : ∀ i : ℕ, {u | G.dist v u = i} ≠ Set.univ)
      (sub : ∀ i : ℕ, BfsOneStarLE (G.induce {u | G.dist v u = i}) d) :
      BfsOneStarLE G (d+1)

private theorem completeGraph_transfer {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (h : G = ⊤) : H = ⊤ := by
  ext u v
  have h1 := (f.symm.map_adj_iff (v := u) (w := v)).symm
  have h2 := (congrArg (fun g : SimpleGraph V => g.Adj (f.symm u) (f.symm v)) h).to_iff
  exact h1.trans (h2.trans (by simp only [top_adj, f.symm.injective.ne_iff]))

private theorem distance_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (hc : G.Connected) (u v : V) :
    H.dist (f u) (f v) = G.dist u v := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist u v
  obtain ⟨q, hq⟩ := (f.connected_iff.mp hc).exists_walk_length_eq_dist (f u) (f v)
  apply Nat.le_antisymm
  · have h := H.dist_le (p.map f.toHom)
    change H.dist (f u) (f v) ≤ (p.map f.toHom).length at h
    simpa only [Walk.length_map, hp] using h
  · have h := G.dist_le (q.map f.symm.toHom)
    change G.dist (f.symm (f u)) (f.symm (f v)) ≤ (q.map f.symm.toHom).length at h
    simpa only [Walk.length_map, hq, RelIso.symm_apply_apply] using h

private def componentIso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (C : G.ConnectedComponent) :
    C.toSimpleGraph ≃g (f.connectedComponentEquiv C).toSimpleGraph where
  __ := C.isoEquivSupp f
  map_rel_iff' := f.map_adj_iff

/-- A relabeling preserves starred BFS certificates. -/
theorem BfsOneStarLE.of_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ}
    (h : BfsOneStarLE G d) (f : G ≃g H) : BfsOneStarLE H d := by
  induction h generalizing W with
  | complete h => exact .complete (completeGraph_transfer f h)
  | components hd _ ih =>
    refine .components (fun hh => hd (f.connected_iff.mpr hh)) fun C => ?_
    let C' := f.connectedComponentEquiv.symm C
    have heq : f.connectedComponentEquiv C' = C := Equiv.apply_symm_apply ..
    exact heq ▸ ih C' (componentIso f C')
  | @delete V G d hc hn v _ ih =>
    refine .delete (f.connected_iff.mp hc)
      (fun hh => hn (completeGraph_transfer f.symm hh)) (f v) ?_
    have hcast : Set.BijOn f ({v}ᶜ : Set V) ({f v}ᶜ : Set W) := by
      have hs : ({v}ᶜ : Set V) = f ⁻¹' ({f v}ᶜ : Set W) := by
        ext u
        simp [f.injective.eq_iff]
      rw [hs]
      exact f.bijective.bijOn_preimage
    exact ih (f.induce hcast)
  | @windows V G d hc hn v hp _ ih =>
    let old (i : ℕ) : Set V := {u | G.dist v u = i}
    let new (i : ℕ) : Set W := {u | H.dist (f v) u = i}
    have hset (i : ℕ) : old i = f ⁻¹' new i := by
      ext u
      change (G.dist v u = i) ↔
        (H.dist (f v) (f u) = i)
      rw [distance_iso f hc v u]
    refine .windows (f.connected_iff.mp hc)
      (fun hh => hn (completeGraph_transfer f.symm hh)) (f v) ?_ ?_
    · intro i heq
      exact hp i (by change old i = _; rw [hset i, show new i = Set.univ from heq]; rfl)
    · intro i
      apply ih i
      exact f.induce (show Set.BijOn f (old i) (new i) by
        rw [hset i]; exact f.bijective.bijOn_preimage)

/-- A whole connected component inherits the enclosing graph's
starred BFS budget, including when the graph itself is connected. -/
theorem BfsOneStarLE.component {V : Type} {G : SimpleGraph V} {d : ℕ}
    (h : BfsOneStarLE G d) (C : G.ConnectedComponent) :
    BfsOneStarLE C.toSimpleGraph d := by
  by_cases hc : G.Connected
  · have hfull : ∀ v : V, v ∈ C := fun v =>
      (C.mem_supp_iff v).mpr (by
        obtain ⟨u, hu⟩ := C.exists_rep
        exact (ConnectedComponent.sound (hc v u)).trans hu)
    let f : G ≃g C.toSimpleGraph := {
      toFun := fun v => ⟨v, hfull v⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.ext rfl
      map_rel_iff' := Iff.rfl
    }
    exact h.of_iso f
  · cases h with
    | complete h =>
      have hh : C.toSimpleGraph = ⊤ := by
        ext u v
        have hb := C.toSimpleGraph_adj u.property v.property
        have ht := (congrArg (fun g : SimpleGraph V => g.Adj u.val v.val) h).to_iff
        exact hb.trans (ht.trans (by simp [Subtype.val_injective.ne_iff]))
      exact .complete hh
    | components _ hs => exact hs C
    | delete hh => exact (hc hh).elim
    | windows hh => exact (hc hh).elim

/-- The BFS rule at this root cannot have budget d+1 if a connected
piece exceeding d is isolated in one of its single-layer windows. -/
theorem bfs_root_blocked {V : Type} {G : SimpleGraph V} {s : Set V}
    {root : V} {L d : ℕ}
    (hd : ∀ v ∈ s, G.dist root v = L)
    (hboundary : ∀ ⦃u v⦄, G.Adj u v → u ∈ s → v ∉ s → G.dist root v < L)
    (hconn : (G.induce s).Connected)
    (hdepth : ¬ BfsOneStarLE (G.induce s) d) :
    ¬ (∀ i : ℕ, BfsOneStarLE (G.induce {u | G.dist root u = i}) d) := by
  intro hwin
  obtain ⟨C, ⟨f⟩⟩ := isolated_in_one_layer_window hd hboundary hconn
  exact hdepth (((hwin L).component C).of_iso f.symm)

open SimpleGraph

private theorem walk_depth_change {V : Type} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (depth : V → ℕ)
    (h : ∀ ⦃a b⦄, G.Adj a b → depth b ≤ depth a + 1) :
    depth v ≤ depth u + p.length := by
  induction p with
  | nil => simp
  | cons hab p ih =>
    have hab' := h hab
    rw [Walk.length_cons]
    omega

private theorem distance_depth_change {V : Type} {G : SimpleGraph V} {u v : V}
    (hc : G.Connected) (depth : V → ℕ)
    (h : ∀ ⦃a b⦄, G.Adj a b → depth b ≤ depth a + 1) :
    depth v ≤ depth u + G.dist u v := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist u v
  rw [← hp]
  exact walk_depth_change p depth h

/-- A block's hub is none. Stage zero is an original vertex; stages 1–3
are the internal vertices on its connector to the hub. -/
private def blockAdj {V : Type} (G : SimpleGraph V) :
    Option (V × Fin 4) → Option (V × Fin 4) → Prop
  | none, none => False
  | none, some (_, i) => i = 3
  | some (_, i), none => i = 3
  | some (v, i), some (w, j) =>
    (i = 0 ∧ j = 0 ∧ G.Adj v w) ∨ (v = w ∧ (i.val+1 = j.val ∨ j.val+1 = i.val))

/-- A path of hubs with separate length-four connectors to the vertices
of a copy of H at each hub. -/
def spineOfCopies {V : Type} (H : SimpleGraph V) (m : ℕ) :
    SimpleGraph (Fin m × Option (V × Fin 4)) where
  Adj u v := (u.1 = v.1 ∧ blockAdj H u.2 v.2) ∨
    (u.2 = none ∧ v.2 = none ∧ (u.1.val+1 = v.1.val ∨ v.1.val+1 = u.1.val))
  symm := ⟨by
    rintro ⟨i, oi⟩ ⟨j, oj⟩ (⟨rfl, h⟩ | ⟨rfl, rfl, h⟩)
    · refine Or.inl ⟨rfl, ?_⟩
      cases oi <;> cases oj
      · exact h
      · exact h
      · exact h
      · rcases h with ⟨ha, hb, hadj⟩ | ⟨heq, hstep⟩
        · exact Or.inl ⟨hb, ha, hadj.symm⟩
        · exact Or.inr ⟨heq.symm, hstep.symm⟩
    · exact Or.inr ⟨rfl, rfl, h.symm⟩⟩
  loopless := ⟨by
    rintro ⟨i, oi⟩ (⟨_, h⟩ | ⟨_, _, h⟩)
    · cases oi with
      | none => exact h
      | some v =>
        obtain ⟨u, t⟩ := v
        rcases h with ⟨_, _, hadj⟩ | ⟨_, hstep⟩
        · exact H.irrefl hadj
        · omega
    · omega⟩

private def spineHeight {V : Type} {m : ℕ} (i : Fin m)
    (v : Fin m × Option (V × Fin 4)) : ℕ :=
  if v.1 = i then
    match v.2 with
    | none => 0
    | some (_, k) => 4-k.val
  else 0

private theorem spineHeight_step {V : Type} {H : SimpleGraph V} {m : ℕ}
    (i : Fin m) {u v : Fin m × Option (V × Fin 4)}
    (h : (spineOfCopies H m).Adj u v) :
    spineHeight i v ≤ spineHeight i u + 1 := by
  rcases u with ⟨a, x⟩
  rcases v with ⟨b, y⟩
  rcases h with ⟨rfl, h⟩ | ⟨rfl, rfl, _⟩
  · by_cases hab : a = i
    · cases x with
      | none =>
        cases y with
        | none => simp [spineHeight]
        | some v =>
          rcases v with ⟨v, k⟩
          change k = 3 at h
          subst k
          simp [spineHeight, hab]
      | some u =>
        rcases u with ⟨u, j⟩
        cases y with
        | none => simp [spineHeight, hab]
        | some v =>
          rcases v with ⟨v, k⟩
          simp only [spineHeight, hab, ite_true]
          rcases h with ⟨rfl, rfl, _⟩ | ⟨_, hstep⟩
          · omega
          · omega
    · simp [spineHeight, hab]
  · simp [spineHeight]

private theorem spine_window_component {V : Type} {H : SimpleGraph V} {m : ℕ}
    (hc : H.Connected) {U : Set (Fin m × Option (V × Fin 4))}
    (hU : ((spineOfCopies H m).induce U).Connected)
    (i : Fin m) (intact : ∀ x, (i,x) ∈ U) (root : U) (hr : root.val.1 ≠ i) {d : ℕ}
    (hdepth : ¬ BfsOneStarLE H d) :
    ¬ (∀ j : ℕ, BfsOneStarLE (((spineOfCopies H m).induce U).induce
       {v | ((spineOfCopies H m).induce U).dist root v = j}) d) := by
  let G := (spineOfCopies H m).induce U
  let hub : U := ⟨(i,none), intact none⟩
  let pathVert (v : V) (j : Fin 4) : U := ⟨(i, some (v,j)), intact _⟩
  let S : Set U := {x | x.val.1 = i ∧ x.val.2.isSome}
  let part : Set U := {x | ∃ v, x = pathVert v 0}
  have entry : hasCommonEntry G S hub := by
    intro ⟨⟨a,x⟩, ha⟩ ⟨⟨b,y⟩, hb⟩ h hu hv
    change b = i ∧ y.isSome at hv
    obtain ⟨hbi, hy⟩ := hv
    subst b
    cases y with
    | none => contradiction
    | some y =>
      change ¬(a = i ∧ x.isSome) at hu
      rcases h with ⟨rfl, _⟩ | ⟨_, hf, _⟩
      · cases x
        · rfl
        · simp at hu
      · contradiction
  have rootOutside : root ∉ S := fun h => hr h.1
  have pathAdj (v : V) (j k : Fin 4)
      (hj : j.val+1 = k.val ∨ k.val+1 = j.val) : G.Adj (pathVert v j) (pathVert v k) :=
    Or.inl ⟨rfl, Or.inr ⟨rfl, hj⟩⟩
  have pathWalk3 (v : V) : G.Adj hub (pathVert v 3) := Or.inl ⟨rfl, rfl⟩
  let w3 (v : V) : G.Walk hub (pathVert v 3) := (pathWalk3 v).toWalk
  let w2 (v : V) : G.Walk hub (pathVert v 2) := (w3 v).concat (pathAdj v 3 2 (by decide))
  let w1 (v : V) : G.Walk hub (pathVert v 1) := (w2 v).concat (pathAdj v 2 1 (by decide))
  let w0 (v : V) : G.Walk hub (pathVert v 0) := (w1 v).concat (pathAdj v 1 0 (by decide))
  have hdist (v : V) : G.dist hub (pathVert v 0) = 4 := by
    apply Nat.le_antisymm
    · exact G.dist_le (w0 v)
    · have hh := distance_depth_change hU (fun x : U => spineHeight i x.val)
        (fun _ _ ha => spineHeight_step i ha) (u := hub) (v := pathVert v 0)
      simpa [spineHeight, hub, pathVert] using hh
  have hdis (v : V) : G.dist root (pathVert v 0) = G.dist root hub+4 := by
    rw [distance_add_of_common_entry hU entry rootOutside,
      hdist v]
    exact ⟨rfl, rfl⟩
  have hbd : ∀ ⦃p q⦄, G.Adj p q → p ∈ part → q ∉ part →
      G.dist root q < G.dist root hub+4 := by
    intro p ⟨⟨j, x⟩, hx⟩ hadj ⟨v, heq⟩ hnot
    subst p
    rcases hadj with ⟨hji, h⟩ | ⟨hab, _, _⟩
    · change i = j at hji
      subst j
      cases x with
      | none => exact ((by decide : (0 : Fin 4) ≠ 3) h).elim
      | some a =>
        obtain ⟨w,t⟩ := a
        rcases h with ⟨_, ht, _⟩ | ⟨hw, ht⟩
        · subst t
          exact (hnot ⟨w, Subtype.ext rfl⟩).elim
        · have ht' : t = 1 := Fin.ext (by omega)
          subst t
          have h1 := hU.dist_triangle (u := root) (v := hub) (w := pathVert w 1)
          change G.dist root (pathVert w 1) ≤
            G.dist root hub + G.dist hub (pathVert w 1) at h1
          have h2 : G.dist hub (pathVert w 1) ≤ 3 := G.dist_le (w1 w)
          change G.dist root (pathVert w 1) < G.dist root hub+4
          omega
    · contradiction
  let f : H ≃g G.induce part := {
    toFun := fun v => ⟨pathVert v 0, ⟨v, rfl⟩⟩
    invFun := fun w => Classical.choose w.property
    left_inv := fun v => by
      have h := (Classical.choose_spec (show (pathVert v 0) ∈ part from ⟨v,rfl⟩))
      exact (Prod.mk.inj (Option.some.inj (congrArg (fun p : U => p.val.2) h))).1.symm
    right_inv := fun v => Subtype.ext (Classical.choose_spec v.property).symm
    map_rel_iff' := by
      intro a b
      change ((i = i ∧ blockAdj H (some (a,0)) (some (b,0))) ∨
        ((some (a,0) : Option (V × Fin 4)) = none ∧ some (b,0) = none ∧
         (i.val+1 = i.val ∨ i.val+1 = i.val))) ↔ H.Adj a b
      simp [blockAdj]
  }
  apply bfs_root_blocked (s := part) (L := G.dist root hub+4)
    (fun _ ⟨v, hv⟩ => hv.symm ▸ hdis v) hbd (f.connected_iff.mp hc)
  exact fun h => hdepth (h.of_iso f.symm)

private def IntactRun {V : Type} {m : ℕ} (U : Set (Fin m × Option (V × Fin 4)))
    (s : Finset (Fin m)) : Prop :=
  (∀ i ∈ s, ∀ x, (i,x) ∈ U) ∧
    ∀ i ∈ s, ∀ j ∈ s, ∀ k : Fin m, i ≤ k → k ≤ j → (k,none) ∈ U

private theorem spine_hubs_reachable {V : Type} {H : SimpleGraph V} {m : ℕ}
    {U : Set (Fin m × Option (V × Fin 4))} (i j : Fin m) (hij : i ≤ j)
    (h : ∀ k : Fin m, i ≤ k → k ≤ j → (k,none) ∈ U) :
    ((spineOfCopies H m).induce U).Reachable ⟨(i,none), h i le_rfl hij⟩
      ⟨(j,none), h j hij le_rfl⟩ := by
  classical
  by_cases heq : i = j
  · subst j
    exact Reachable.refl _
  · let j' : Fin m := ⟨j.val-1, by have := j.isLt; omega⟩
    have hij' : i ≤ j' := by
      have hne : i.val ≠ j.val := fun h => heq (Fin.ext h)
      change i.val ≤ j.val at hij
      change i.val ≤ j.val-1
      omega
    have hj' : j' ≤ j := Nat.sub_le _ _
    have hprev := spine_hubs_reachable (H := H) i j' hij' (fun k hki hkj => h k hki (hkj.trans hj'))
    have ha : ((spineOfCopies H m).induce U).Adj
        ⟨(j',none), h j' hij' hj'⟩ ⟨(j,none), h j hij le_rfl⟩ :=
      Or.inr ⟨rfl, rfl, Or.inl (by
        have hne : i.val ≠ j.val := fun h => heq (Fin.ext h)
        change i.val ≤ j.val at hij
        change (j.val-1)+1 = j.val
        omega)⟩
    exact hprev.trans ha.reachable
termination_by j.val
decreasing_by
  have hne : i.val ≠ j.val := fun h => heq (Fin.ext h)
  change i.val ≤ j.val at hij
  simpa [j'] using (show j.val-1 < j.val by omega)

private theorem spine_block_reaches_hub {V : Type} {H : SimpleGraph V} {m : ℕ}
    {U : Set (Fin m × Option (V × Fin 4))} (i : Fin m) (h : ∀ x, (i,x) ∈ U)
    (v : Option (V × Fin 4)) :
    ((spineOfCopies H m).induce U).Reachable ⟨(i,none), h none⟩ ⟨(i,v), h v⟩ := by
  let G := (spineOfCopies H m).induce U
  let hub : U := ⟨(i,none), h none⟩
  cases v with
  | none => exact Reachable.refl _
  | some v =>
    obtain ⟨v, j⟩ := v
    let atStage (k : Fin 4) : U := ⟨(i,some (v,k)), h _⟩
    have hnext (k l : Fin 4) (hh : l.val+1 = k.val) : G.Adj (atStage k) (atStage l) :=
      Or.inl ⟨rfl, Or.inr ⟨rfl, Or.inr hh⟩⟩
    have h3 : G.Reachable hub (atStage 3) :=
      (show G.Adj hub (atStage 3) from Or.inl ⟨rfl,rfl⟩).reachable
    have h2 := h3.trans (hnext 3 2 (by decide)).reachable
    have h1 := h2.trans (hnext 2 1 (by decide)).reachable
    have h0 := h1.trans (hnext 1 0 (by decide)).reachable
    fin_cases j <;> assumption

private noncomputable def componentImageIso {V : Type} {G : SimpleGraph V} {U : Set V}
    (C : (G.induce U).ConnectedComponent) :
    C.toSimpleGraph ≃g G.induce (Subtype.val '' C.supp) where
  toFun := fun v => ⟨v.val.val, ⟨v.val, v.property, rfl⟩⟩
  invFun := fun v => ⟨Classical.choose v.property, (Classical.choose_spec v.property).1⟩
  left_inv := fun v => Subtype.ext (Subtype.ext
    (Classical.choose_spec (show v.val.val ∈ Subtype.val '' C.supp from
      ⟨v.val, v.property, rfl⟩)).2)
  right_inv := fun v => Subtype.ext (Classical.choose_spec v.property).2
  map_rel_iff' := Iff.rfl

private theorem intact_run_in_component {V : Type} {H : SimpleGraph V} {m : ℕ}
    {U : Set (Fin m × Option (V × Fin 4))} {s : Finset (Fin m)} (hs : s.Nonempty)
    (hr : IntactRun U s) :
    ∃ C : ((spineOfCopies H m).induce U).ConnectedComponent,
      IntactRun (Subtype.val '' C.supp) s := by
  let G := (spineOfCopies H m).induce U
  obtain ⟨a, ha⟩ := hs
  let anchor : U := ⟨(a,none), hr.1 a ha none⟩
  let C := G.connectedComponentMk anchor
  have hreach (i : Fin m) (hi : i ∈ s) :
      G.Reachable anchor ⟨(i,none), hr.1 i hi none⟩ := by
    rcases le_total a i with hai | hia
    · exact spine_hubs_reachable a i hai (hr.2 a ha i hi)
    · exact (spine_hubs_reachable i a hia (hr.2 i hi a ha)).symm
  have hmem (v : U) (hv : G.Reachable anchor v) : v.val ∈ Subtype.val '' C.supp :=
    ⟨v, (C.mem_supp_iff v).mpr (ConnectedComponent.sound hv.symm), rfl⟩
  refine ⟨C, ?_, ?_⟩
  · intro i hi x
    exact hmem ⟨(i,x), hr.1 i hi x⟩
      ((hreach i hi).trans (spine_block_reaches_hub i (hr.1 i hi) x))
  · intro i hi j hj k hik hkj
    have hik' : G.Reachable ⟨(i,none), hr.1 i hi none⟩ ⟨(k,none), hr.2 i hi j hj k hik hkj⟩ :=
      spine_hubs_reachable i k hik (fun l hil hlk => hr.2 i hi j hj l hil (hlk.trans hkj))
    exact hmem ⟨(k,none), hr.2 i hi j hj k hik hkj⟩ ((hreach i hi).trans hik')

private def deletedSpineIso {V : Type} {G : SimpleGraph V} {U : Set V} (r : U) :
    ((G.induce U).induce ({r}ᶜ : Set U)) ≃g G.induce (U \ {r.val}) where
  toFun := fun v => ⟨v.val.val, v.val.property,
    fun he => v.property (Subtype.ext he)⟩
  invFun := fun v => ⟨⟨v.val, v.property.1⟩,
    fun he => v.property.2 (congrArg Subtype.val he)⟩
  left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
  right_inv := fun _ => Subtype.ext rfl
  map_rel_iff' := Iff.rfl

private theorem survives_one_deletion {V : Type} {m : ℕ}
    {U : Set (Fin m × Option (V × Fin 4))} (r : U)
    {s : Finset (Fin m)} {q : ℕ} (h : IntactRun U s) (hs : 2*q+1 ≤ s.card) :
    ∃ t : Finset (Fin m), q ≤ t.card ∧ IntactRun (U \ {r.val}) t := by
  classical
  let a := r.val.1
  have hwhole (i : Fin m) (hi : i ∈ s) (hr : i ≠ a) (x : Option (V × Fin 4)) :
      (i,x) ∈ U \ {r.val} := ⟨h.1 i hi x, fun he => hr (congrArg Prod.fst he)⟩
  by_cases he : r.val.2 = none
  · obtain hleft | hright := spine_split_has_many s a hs
    · refine ⟨s.filter (· < a), hleft, ?_, ?_⟩
      · intro i hi
        exact hwhole i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2.ne
      · intro i hi j hj k hik hkj
        obtain ⟨hi', _⟩ := Finset.mem_filter.mp hi
        obtain ⟨hj', hja⟩ := Finset.mem_filter.mp hj
        exact ⟨h.2 i hi' j hj' k hik hkj,
          fun hke => (hkj.trans_lt hja).ne (congrArg Prod.fst hke)⟩
    · refine ⟨s.filter (a < ·), hright, ?_, ?_⟩
      · intro i hi
        exact hwhole i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2.ne'
      · intro i hi j hj k hik hkj
        obtain ⟨hi', hai⟩ := Finset.mem_filter.mp hi
        obtain ⟨hj', _⟩ := Finset.mem_filter.mp hj
        exact ⟨h.2 i hi' j hj' k hik hkj,
          fun hke => (hai.trans_le hik).ne' (congrArg Prod.fst hke)⟩
  · refine ⟨s.erase a, ?_, ?_, ?_⟩
    · by_cases hmem : a ∈ s
      · rw [Finset.card_erase_of_mem hmem]
        omega
      · rw [Finset.erase_eq_of_notMem hmem]
        omega
    · intro i hi
      exact hwhole i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
    · intro i hi j hj k hik hkj
      exact ⟨h.2 i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) k hik hkj,
        fun heq => he (congrArg Prod.snd heq).symm⟩

private theorem connected_certificate_cases {V : Type} {G : SimpleGraph V} {d : ℕ}
    (hc : G.Connected) (hn : G ≠ ⊤) (h : BfsOneStarLE G d) :
    ∃ e, d = e+1 ∧
      ((∃ v : V, BfsOneStarLE (G.induce ({v}ᶜ : Set V)) e) ∨
       (∃ v : V, ∀ i : ℕ, BfsOneStarLE
          (G.induce {u | G.dist v u = i}) e)) := by
  cases h with
  | complete h => exact (hn h).elim
  | components h _ => exact (h hc).elim
  | delete _ _ r hs => exact ⟨_, rfl, Or.inl ⟨r, hs⟩⟩
  | windows _ _ r _ hs => exact ⟨_, rfl, Or.inr ⟨r, hs⟩⟩

/-- Robust lower bound for the spine of copies, even after deletions. -/
theorem spine_run_bfs_lower {V : Type} {H : SimpleGraph V} (hc : H.Connected) {m : ℕ}
    (d : ℕ) (hH : ∀ e < d, ¬ BfsOneStarLE H e)
    (U : Set (Fin m × Option (V × Fin 4))) (s : Finset (Fin m))
    (hs : 2^(d+1)-1 ≤ s.card) (hr : IntactRun U s) :
    ¬ BfsOneStarLE ((spineOfCopies H m).induce U) d := by
  induction d generalizing U s with
  | zero =>
    intro h
    have hpos : 0 < s.card := by simpa using hs
    obtain ⟨C, hC⟩ := intact_run_in_component (H := H) (Finset.card_pos.mp hpos) hr
    let U' := Subtype.val '' C.supp
    let G := (spineOfCopies H m).induce U'
    have hhc : G.Connected := (componentImageIso C).connected_iff.mp C.connected_toSimpleGraph
    have hcert := (h.component C).of_iso (componentImageIso C)
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    obtain ⟨v⟩ := hc.nonempty
    have hnc : G ≠ ⊤ := by
      intro he
      let u : U' := ⟨(i,none), hC.1 i hi none⟩
      let w : U' := ⟨(i,some (v,0)), hC.1 i hi (some (v,0))⟩
      have hne : u ≠ w := by simp [u,w]
      have ha : G.Adj u w := he.symm ▸ (top_adj _ _).mpr hne
      change (i = i ∧ (0 : Fin 4) = 3) ∨
        (none = (none : Option (V × Fin 4)) ∧ some (v, (0 : Fin 4)) = none ∧
         (i.val+1 = i.val ∨ i.val+1 = i.val)) at ha
      simp at ha
    obtain ⟨_, hh, _⟩ := connected_certificate_cases hhc hnc hcert
    omega
  | succ d ih =>
    intro h
    have hpow : 0 < (2 : ℕ)^(d+1) := pow_pos (by decide) _
    have hsize : 2*(2^(d+1)-1)+1 ≤ s.card := by
      rw [show d+1+1 = (d+1)+1 by omega, pow_succ] at hs
      omega
    have hpos : 0 < s.card := by omega
    obtain ⟨C, hC⟩ := intact_run_in_component (H := H) (Finset.card_pos.mp hpos) hr
    let U' := Subtype.val '' C.supp
    let G := (spineOfCopies H m).induce U'
    have hhc : G.Connected := (componentImageIso C).connected_iff.mp C.connected_toSimpleGraph
    have hcert := (h.component C).of_iso (componentImageIso C)
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    obtain ⟨v⟩ := hc.nonempty
    have hnc : G ≠ ⊤ := by
      intro he
      let u : U' := ⟨(i,none), hC.1 i hi none⟩
      let w : U' := ⟨(i,some (v,0)), hC.1 i hi (some (v,0))⟩
      have hne : u ≠ w := by simp [u,w]
      have ha : G.Adj u w := he.symm ▸ (top_adj _ _).mpr hne
      change (i = i ∧ (0 : Fin 4) = 3) ∨
        (none = (none : Option (V × Fin 4)) ∧ some (v, (0 : Fin 4)) = none ∧
         (i.val+1 = i.val ∨ i.val+1 = i.val)) at ha
      simp at ha
    obtain ⟨e, he, hstep⟩ := connected_certificate_cases hhc hnc hcert
    have he' : e = d := by omega
    subst e
    obtain ⟨r, hd⟩ | ⟨r, hw⟩ := hstep
    · obtain ⟨t, hcard, hr'⟩ := survives_one_deletion r hC hsize
      exact ih (fun e he => hH e (by omega)) _ t hcard hr' (hd.of_iso (deletedSpineIso r))
    · have hlo : 1 < s.card := by
        have hp : 1 ≤ 2^d := pow_pos (show 0 < (2 : ℕ) by decide) _
        rw [pow_succ] at hpow
        have hh : 2 ≤ 2^(d+1) := by rw [pow_succ]; omega
        omega
      obtain ⟨i', hi', hne⟩ := Finset.exists_mem_ne hlo r.val.1
      exact spine_window_component hc hhc i' (hC.1 i' hi') r hne.symm
        (hH d (by omega)) hw


private theorem spine_connected {V : Type} (H : SimpleGraph V) {m : ℕ} (hm : 0 < m) :
    (spineOfCopies H m).Connected := by
  let S := spineOfCopies H m
  let G := S.induce Set.univ
  have hG : G.Connected := by
    apply (connected_iff_exists_forall_reachable (G := G)).mpr
    refine ⟨⟨(⟨0,hm⟩, none), trivial⟩, ?_⟩
    rintro ⟨⟨i,x⟩, _⟩
    have hi : (⟨0,hm⟩ : Fin m) ≤ i := Nat.zero_le _
    exact (spine_hubs_reachable (H := H) ⟨0,hm⟩ i hi
      (fun _ _ _ => Set.mem_univ _)).trans
      (spine_block_reaches_hub (H := H) i (fun _ => Set.mem_univ _) x)
  exact S.induceUnivIso.connected_iff.mp hG

private def spineVertex : ℕ → Type
  | 0 => Unit
  | n+1 => Fin (2^(n+1)-1) × Option (spineVertex n × Fin 4)

private def spineFamily : (n : ℕ) → SimpleGraph (spineVertex n)
  | 0 => ⊤
  | n+1 => spineOfCopies (spineFamily n) (2^(n+1)-1)

@[instance_reducible] private def spineVertexFintype (n : ℕ) : Fintype (spineVertex n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Fintype (Fin (2^(n+1)-1) × Option (spineVertex n × Fin 4)))

private theorem spineFamily_connected (n : ℕ) : (spineFamily n).Connected := by
  cases n with
  | zero => exact (connected_top : (⊤ : SimpleGraph Unit).Connected)
  | succ n =>
    apply spine_connected
    have hp : 0 < (2 : ℕ)^n := pow_pos (by decide) _
    rw [pow_succ]
    omega

/-- The actual spine family has unbounded starred BFS depth. -/
theorem spineFamily_bfs_unbounded (n : ℕ) : ∀ d < n, ¬ BfsOneStarLE (spineFamily n) d := by
  induction n with
  | zero => intro d hd; omega
  | succ n ih =>
    intro d hd h
    let m := 2^(n+1)-1
    let G := spineOfCopies (spineFamily n) m
    have h' : BfsOneStarLE G d := h
    have hcert := h'.of_iso G.induceUnivIso.symm
    have hpow : 2^(d+1) ≤ (2 : ℕ)^(n+1) := Nat.pow_le_pow_right (by decide) (by omega)
    apply spine_run_bfs_lower (spineFamily_connected n) d (fun e he => ih e (by omega))
      Set.univ Finset.univ (by simpa [m] using Nat.sub_le_sub_right hpow 1) ?_ hcert
    exact ⟨fun _ _ _ => trivial, fun _ _ _ _ _ _ _ => trivial⟩


private def hubColor {m : ℕ} (i : Fin m) : Fin 3 := ⟨i.val % 2, by omega⟩

private def liftColor {V : Type} (c : V → Fin 3) {m : ℕ} :
    Fin m × Option (V × Fin 4) → Fin 3
  | (i, none) => hubColor i
  | (i, some (v, k)) =>
    if k = 0 then c v else if k = 1 then
      (if c v = 0 then 1 else 0)
    else if k = 2 then 2 else if hubColor i = 0 then 1 else 0

private theorem liftColor_valid {V : Type} {H : SimpleGraph V} {m : ℕ}
    (c : V → Fin 3) (hc : ∀ ⦃u v⦄, H.Adj u v → c u ≠ c v) :
    ∀ ⦃u v⦄, (spineOfCopies H m).Adj u v → liftColor c u ≠ liftColor c v := by
  rintro ⟨i,x⟩ ⟨j,y⟩ (⟨rfl,h⟩ | ⟨rfl,rfl,h⟩)
  · cases x <;> cases y
    · exact h.elim
    · rename_i a
      obtain ⟨v,k⟩ := a
      change k = 3 at h
      subst k
      simp [liftColor]
      split <;> simp_all [hubColor]
    · rename_i a
      obtain ⟨v,k⟩ := a
      change k = 3 at h
      subst k
      simp [liftColor]
      split <;> simp_all [hubColor]
    · rename_i a b
      obtain ⟨v,k⟩ := a
      obtain ⟨w,l⟩ := b
      rcases h with ⟨rfl,rfl,hadj⟩ | ⟨rfl,hstep⟩
      · simpa [liftColor] using hc hadj
      · fin_cases k <;> fin_cases l <;> simp [liftColor] at * <;>
          split_ifs <;> simp_all [ne_comm]
  · change i.val + 1 = j.val ∨ j.val + 1 = i.val at h
    simp [liftColor,hubColor]
    intro he
    omega

theorem three_colour_single_layer (d : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), G.Connected ∧
      (∃ c : V → Fin 3, ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v) ∧ ¬ BfsOneStarLE G d := by
  have color (n : ℕ) : ∃ c : spineVertex n → Fin 3,
      ∀ ⦃u v⦄, (spineFamily n).Adj u v → c u ≠ c v := by
    induction n with
    | zero =>
      refine ⟨fun _ => 0, ?_⟩
      intro u v ha
      exact (ha.ne (Subsingleton.elim (α := Unit) _ _ : (u : Unit) = v)).elim
    | succ n ih =>
      obtain ⟨c,hc⟩ := ih
      exact ⟨liftColor c, liftColor_valid c hc⟩
  exact ⟨_, spineVertexFintype (d+1), _, spineFamily_connected (d+1), color (d+1),
    spineFamily_bfs_unbounded (d+1) d (by omega)⟩
#print axioms three_colour_single_layer
inductive BfsOneLE : {V : Type} → SimpleGraph V → ℕ → Prop
  | complete {V : Type} {G : SimpleGraph V} {d : ℕ}
      (h : G = ⊤) (hcard : Nat.card V ≤ d) : BfsOneLE G d
  | components {V : Type} {G : SimpleGraph V} {d : ℕ}
      (h : ¬ G.Connected) (sub : ∀ C : G.ConnectedComponent, BfsOneLE C.toSimpleGraph d) :
      BfsOneLE G d
  | delete {V : Type} {G : SimpleGraph V} {d : ℕ}
      (hc : G.Connected) (hn : G ≠ ⊤) (v : V)
      (sub : BfsOneLE (G.induce ({v}ᶜ : Set V)) d) : BfsOneLE G (d+1)
  | windows {V : Type} {G : SimpleGraph V} {d : ℕ}
      (hc : G.Connected) (hn : G ≠ ⊤) (v : V)
      (proper : ∀ i : ℕ, {u | G.dist v u = i} ≠ Set.univ)
      (sub : ∀ i : ℕ, BfsOneLE (G.induce {u | G.dist v u = i}) d) :
      BfsOneLE G (d+1)
theorem BfsOneLE.starred {V : Type} {G : SimpleGraph V} {d : ℕ}
    (h : BfsOneLE G d) : BfsOneStarLE G d := by
  induction h with
  | complete h _ => exact .complete h
  | components hd _ ih => exact .components hd ih
  | delete hc hn v _ ih => exact .delete hc hn v ih
  | windows hc hn v hp _ ih => exact .windows hc hn v hp ih

/-- Table 2, row for bounded chromatic number, both single-layer columns. -/
theorem table_two_chromatic (d : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), G.Connected ∧
      (∃ c : V → Fin 3, ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v) ∧
      ¬ BfsOneStarLE G d ∧ ¬ BfsOneLE G d := by
  obtain ⟨V, inst, G, h, c, hs⟩ := three_colour_single_layer d
  exact ⟨V, inst, G, h, c, hs, fun hw => hs hw.starred⟩

#print axioms table_two_chromatic
