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

/-- A two-layer window of the induced graph has a matching ambient window
when the distance labels differ by the fixed nonnegative offset. -/
theorem shifted_two_layer_window {V : Type} {G : SimpleGraph V} {s : Set V}
    {root : V} {entry : s} {δ : ℕ}
    (h : ∀ v : s, G.dist root v.val = δ + (G.induce s).dist entry v) (j : ℕ) (v : s) :
    (G.dist root v.val = δ+j ∨ G.dist root v.val = (δ+j)+1) ↔
      ((G.induce s).dist entry v = j ∨ (G.induce s).dist entry v = j+1) := by
  rw [h v]
  omega

/-- An ambient window whose first index precedes the offset can only
capture vertices of the induced root layer. -/
theorem shifted_window_below_offset {V : Type} {G : SimpleGraph V} {s : Set V}
    {root : V} {entry : s} {δ i : ℕ} (v : s)
    (h : G.dist root v.val = δ + (G.induce s).dist entry v) (hi : i < δ)
    (hv : G.dist root v.val = i ∨ G.dist root v.val = i+1) :
    i+1 = δ ∧ (G.induce s).dist entry v = 0 := by
  omega

/-- A surviving set of labels split at a vertex loses at most one label
and leaves enough on one side for the depth-lower-bound induction. -/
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
ambient two-layer window beginning at that layer. -/
theorem isolated_in_two_layer_window {V : Type} {G : SimpleGraph V}
    {s : Set V} {root : V} {L : ℕ}
    (hd : ∀ v ∈ s, G.dist root v = L)
    (hboundary : ∀ ⦃u v⦄, G.Adj u v → u ∈ s → v ∉ s → G.dist root v < L)
    (hconn : (G.induce s).Connected) :
    ∃ C : (G.induce {v | G.dist root v = L ∨ G.dist root v = L+1}).ConnectedComponent,
      Nonempty ((G.induce s) ≃g C.toSimpleGraph) := by
  classical
  let window : Set V := {v | G.dist root v = L ∨ G.dist root v = L+1}
  let W := G.induce window
  let embed : G.induce s ↪g W :=
    G.induceHomOfLE (fun v hv => Or.inl (hd v hv))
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
      change G.dist root c.val = L ∨ G.dist root c.val = L+1 at hw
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

/-- A two-layer starred BFS certificate follows the four rules in §1.2. -/
inductive BfsTwoStarLE : {V : Type} → SimpleGraph V → ℕ → Prop
  | complete {V : Type} {G : SimpleGraph V} {d : ℕ}
      (h : G = ⊤) : BfsTwoStarLE G d
  | components {V : Type} {G : SimpleGraph V} {d : ℕ}
      (h : ¬ G.Connected) (sub : ∀ C : G.ConnectedComponent, BfsTwoStarLE C.toSimpleGraph d) :
      BfsTwoStarLE G d
  | delete {V : Type} {G : SimpleGraph V} {d : ℕ}
      (hc : G.Connected) (hn : G ≠ ⊤) (v : V)
      (sub : BfsTwoStarLE (G.induce ({v}ᶜ : Set V)) d) : BfsTwoStarLE G (d+1)
  | windows {V : Type} {G : SimpleGraph V} {d : ℕ}
      (hc : G.Connected) (hn : G ≠ ⊤) (v : V)
      (proper : ∀ i : ℕ, {u | G.dist v u = i ∨ G.dist v u = i+1} ≠ Set.univ)
      (sub : ∀ i : ℕ, BfsTwoStarLE (G.induce {u | G.dist v u = i ∨ G.dist v u = i+1}) d) :
      BfsTwoStarLE G (d+1)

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
theorem BfsTwoStarLE.of_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ}
    (h : BfsTwoStarLE G d) (f : G ≃g H) : BfsTwoStarLE H d := by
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
    let old (i : ℕ) : Set V := {u | G.dist v u = i ∨ G.dist v u = i+1}
    let new (i : ℕ) : Set W := {u | H.dist (f v) u = i ∨ H.dist (f v) u = i+1}
    have hset (i : ℕ) : old i = f ⁻¹' new i := by
      ext u
      change (G.dist v u = i ∨ G.dist v u = i+1) ↔
        (H.dist (f v) (f u) = i ∨ H.dist (f v) (f u) = i+1)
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
theorem BfsTwoStarLE.component {V : Type} {G : SimpleGraph V} {d : ℕ}
    (h : BfsTwoStarLE G d) (C : G.ConnectedComponent) :
    BfsTwoStarLE C.toSimpleGraph d := by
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
piece exceeding d is isolated in one of its two-layer windows. -/
theorem bfs_root_blocked {V : Type} {G : SimpleGraph V} {s : Set V}
    {root : V} {L d : ℕ}
    (hd : ∀ v ∈ s, G.dist root v = L)
    (hboundary : ∀ ⦃u v⦄, G.Adj u v → u ∈ s → v ∉ s → G.dist root v < L)
    (hconn : (G.induce s).Connected)
    (hdepth : ¬ BfsTwoStarLE (G.induce s) d) :
    ¬ (∀ i : ℕ, BfsTwoStarLE (G.induce {u | G.dist root u = i ∨ G.dist root u = i+1}) d) := by
  intro hwin
  obtain ⟨C, ⟨f⟩⟩ := isolated_in_two_layer_window hd hboundary hconn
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
    (hdepth : ¬ BfsTwoStarLE H d) :
    ¬ (∀ j : ℕ, BfsTwoStarLE (((spineOfCopies H m).induce U).induce
       {v | ((spineOfCopies H m).induce U).dist root v = j ∨
            ((spineOfCopies H m).induce U).dist root v = j+1}) d) := by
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
    (hc : G.Connected) (hn : G ≠ ⊤) (h : BfsTwoStarLE G d) :
    ∃ e, d = e+1 ∧
      ((∃ v : V, BfsTwoStarLE (G.induce ({v}ᶜ : Set V)) e) ∨
       (∃ v : V, ∀ i : ℕ, BfsTwoStarLE
          (G.induce {u | G.dist v u = i ∨ G.dist v u = i+1}) e)) := by
  cases h with
  | complete h => exact (hn h).elim
  | components h _ => exact (h hc).elim
  | delete _ _ r hs => exact ⟨_, rfl, Or.inl ⟨r, hs⟩⟩
  | windows _ _ r _ hs => exact ⟨_, rfl, Or.inr ⟨r, hs⟩⟩

/-- Robust lower bound for the spine of copies, even after deletions. -/
theorem spine_run_bfs_lower {V : Type} {H : SimpleGraph V} (hc : H.Connected) {m : ℕ}
    (d : ℕ) (hH : ∀ e < d, ¬ BfsTwoStarLE H e)
    (U : Set (Fin m × Option (V × Fin 4))) (s : Finset (Fin m))
    (hs : 2^(d+1)-1 ≤ s.card) (hr : IntactRun U s) :
    ¬ BfsTwoStarLE ((spineOfCopies H m).induce U) d := by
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
theorem spineFamily_bfs_unbounded (n : ℕ) : ∀ d < n, ¬ BfsTwoStarLE (spineFamily n) d := by
  induction n with
  | zero => intro d hd; omega
  | succ n ih =>
    intro d hd h
    let m := 2^(n+1)-1
    let G := spineOfCopies (spineFamily n) m
    have h' : BfsTwoStarLE G d := h
    have hcert := h'.of_iso G.induceUnivIso.symm
    have hpow : 2^(d+1) ≤ (2 : ℕ)^(n+1) := Nat.pow_le_pow_right (by decide) (by omega)
    apply spine_run_bfs_lower (spineFamily_connected n) d (fun e he => ih e (by omega))
      Set.univ Finset.univ (by simpa [m] using Nat.sub_le_sub_right hpow 1) ?_ hcert
    exact ⟨fun _ _ _ => trivial, fun _ _ _ _ _ _ _ => trivial⟩

/-- Removing positive-rank vertices whose only possible lower-ranked
neighbor is unique preserves acyclicity of the rank-zero graph. -/
private theorem acyclic_of_pruning_rank {V : Type} [Finite V] {G : SimpleGraph V}
    (rank : V → ℕ)
    (hunique : ∀ ⦃v a b⦄, 0 < rank v → G.Adj v a → G.Adj v b →
      rank a ≤ rank v → rank b ≤ rank v → a = b)
    (hzero : (G.induce {v | rank v = 0}).IsAcyclic) : G.IsAcyclic := by
  classical
  intro v p hc
  let s := p.support.toFinset
  obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image s rank
    ⟨v, List.mem_toFinset.mpr p.start_mem_support⟩
  have hwm : w ∈ p.support := List.mem_toFinset.mp hw
  by_cases hpos : 0 < rank w
  · let q := p.rotate w hwm
    have hq : q.IsCycle := hc.rotate hwm
    have hsupp (x : V) (hx : x ∈ q.support) : x ∈ s := by
      apply List.mem_toFinset.mpr
      rw [← q.cons_tail_support, List.mem_cons] at hx
      exact hx.elim (fun hx => hx.symm ▸ hwm)
        (fun hx => List.mem_of_mem_tail ((p.support_rotate w hwm).mem_iff.mp hx))
    have h1 := hmax q.snd (hsupp _ (q.getVert_mem_support 1))
    have h2 := hmax q.penultimate (hsupp _ (q.getVert_mem_support _))
    exact hq.snd_ne_penultimate (hunique hpos (q.adj_snd hq.not_nil)
      (q.adj_penultimate hq.not_nil).symm h1 h2)
  · have hmem (x : V) (hx : x ∈ p.support) : x ∈ {v | rank v = 0} := by
      have hh := hmax x (List.mem_toFinset.mpr hx)
      change rank x = 0
      omega
    let q := p.induce _ hmem
    have hmap : q.map (SimpleGraph.Embedding.induce _).toHom = p := p.map_induce hmem
    exact hzero q (Walk.IsCycle.of_map (hmap.symm ▸ hc))

/-- Layer indices of the connector, indexed by its old endpoint layer
and by the distance from that endpoint. -/
private def connectorLayer (old : Fin 3) : Fin 4 → Fin 3
  | 0 => old
  | 1 => if old = 0 then 0 else 2
  | 2 => 1
  | 3 => if old = 0 then 2 else 0

private def spineLayer {V : Type} (old : V → Fin 3) {m : ℕ} :
    Fin m × Option (V × Fin 4) → Fin 3
  | (_, none) => 1
  | (_, some (v,j)) => connectorLayer (old v) j

private theorem spineLayer_step {V : Type} {H : SimpleGraph V} {m : ℕ}
    (old : V → Fin 3)
    (hold : ∀ ⦃u v⦄, H.Adj u v → (old u).val ≤ (old v).val+1 ∧
      (old v).val ≤ (old u).val+1)
    {u v : Fin m × Option (V × Fin 4)} (h : (spineOfCopies H m).Adj u v) :
    (spineLayer old u).val ≤ (spineLayer old v).val+1 ∧
      (spineLayer old v).val ≤ (spineLayer old u).val+1 := by
  rcases u with ⟨a, x⟩
  rcases v with ⟨b, y⟩
  rcases h with ⟨_, h⟩ | ⟨rfl, rfl, _⟩
  · cases x with
    | none =>
      cases y with
      | none => exact h.elim
      | some y =>
        obtain ⟨w,j⟩ := y
        change j = 3 at h
        subst j
        simp only [spineLayer, connectorLayer]
        generalize old w = k
        fin_cases k <;> decide
    | some x =>
      obtain ⟨u,i⟩ := x
      cases y with
      | none =>
        change i = 3 at h
        subst i
        simp only [spineLayer, connectorLayer]
        generalize old u = k
        fin_cases k <;> decide
      | some y =>
        obtain ⟨v,j⟩ := y
        rcases h with ⟨rfl,rfl,hadj⟩ | ⟨rfl,hstep⟩
        · simpa [spineLayer, connectorLayer] using hold hadj
        · simp only [spineLayer]
          generalize old u = k
          fin_cases k <;> fin_cases i <;> fin_cases j <;> simp_all [connectorLayer]
  · simp [spineLayer]

private def windowSet {V : Type} (old : V → Fin 3) (i : ℕ) : Set V :=
  {v | (old v).val = i ∨ (old v).val = i+1}

private def connectorRank (old : Fin 3) (i : ℕ) (j : Fin 4) : ℕ :=
  if ∃ t : Fin 4, t.val < j.val ∧ (connectorLayer old t).val ≠ i ∧
      (connectorLayer old t).val ≠ i+1 then 4-j.val else j.val

private def spineRank {V : Type} (old : V → Fin 3) (i : ℕ) {m : ℕ} :
    Fin m × Option (V × Fin 4) → ℕ
  | (_, none) => 0
  | (_, some (v,j)) => connectorRank (old v) i j

private theorem connectorRank_zero (k : Fin 3) (i : ℕ) (j : Fin 4) :
    connectorRank k i j = 0 ↔ j = 0 := by
  classical
  by_cases h : ∃ t : Fin 4, t.val < j.val ∧ (connectorLayer k t).val ≠ i ∧
      (connectorLayer k t).val ≠ i+1
  · simp only [connectorRank, h, ite_true]
    have hj := j.isLt
    obtain ⟨t, ht, _⟩ := h
    constructor
    · omega
    · intro hz
      subst j
      simp at ht
  · rw [connectorRank, ite_eq_right h]
    exact (Fin.ext_iff (a := j) (b := 0)).symm


private def wireLayer (k : Fin 3) (i : Option (Fin 4)) : ℕ :=
  match i with | none => 1 | some j => (connectorLayer k j).val

private def wireRank (k : Fin 3) (i : ℕ) (j : Option (Fin 4)) : ℕ :=
  match j with | none => 0 | some j => connectorRank k i j

private def wireStep (i j : Option (Fin 4)) : Prop :=
  match i,j with
  | none, none => False
  | none, some j => j = 3
  | some i, none => i = 3
  | some i, some j => i.val+1 = j.val ∨ j.val+1 = i.val

private def wireVisible (k : Fin 3) (i : ℕ) (j : Option (Fin 4)) : Prop :=
  wireLayer k j = i ∨ wireLayer k j = i+1

private instance (i j : Option (Fin 4)) : Decidable (wireStep i j) := by
  cases i <;> cases j <;> unfold wireStep <;> infer_instance

private instance (k : Fin 3) (i : ℕ) (j : Option (Fin 4)) :
    Decidable (wireVisible k i j) := by unfold wireVisible; infer_instance

private theorem connector_pruning_check :
    ∀ (k : Fin 3) (i : Fin 3) (u v w : Option (Fin 4)),
      0 < wireRank k i.val u → wireStep u v → wireStep u w →
      wireVisible k i.val u → wireVisible k i.val v → wireVisible k i.val w →
      wireRank k i.val v ≤ wireRank k i.val u →
      wireRank k i.val w ≤ wireRank k i.val u → v = w := by decide

private theorem spine_positive_neighbor {V : Type} {H : SimpleGraph V} {m : ℕ}
    {i : Fin m} {v : V} {j : Fin 4} (hj : j ≠ 0)
    {z : Fin m × Option (V × Fin 4)}
    (h : (spineOfCopies H m).Adj (i,some (v,j)) z) :
    ∃ k : Option (Fin 4), z = (i,k.map fun l => (v,l)) ∧ wireStep (some j) k := by
  rcases z with ⟨a,b⟩
  rcases h with ⟨rfl,h⟩ | ⟨h,_,_⟩
  · cases b with
    | none => exact ⟨none,rfl,h⟩
    | some b =>
      obtain ⟨w,k⟩ := b
      rcases h with ⟨h0,_,_⟩ | ⟨rfl,h⟩
      · exact (hj h0).elim
      · exact ⟨some k,rfl,h⟩
  · contradiction

private theorem spine_pruning_rank_unique {V : Type} {H : SimpleGraph V} {m : ℕ}
    (old : V → Fin 3) (d : ℕ) :
    let W := (spineOfCopies H m).induce (windowSet (spineLayer old) d)
    let rank := fun v : windowSet (spineLayer (m := m) old) d => spineRank old d v.val
    ∀ ⦃v a b⦄, 0 < rank v → W.Adj v a → W.Adj v b →
      rank a ≤ rank v → rank b ≤ rank v → a = b := by
  intro W rank v a b hv hva hvb hla hlb
  obtain ⟨⟨i, u⟩, hu⟩ := v
  cases u with
  | none => exact (show ¬ 0 < (0 : ℕ) by decide) hv |>.elim
  | some u =>
    obtain ⟨v,j⟩ := u
    have hj : j ≠ 0 := fun hz => Nat.ne_of_gt hv ((connectorRank_zero (old v) d j).2 hz)
    obtain ⟨a', ha, hstepa⟩ := spine_positive_neighbor hj hva
    obtain ⟨b', hb, hstepb⟩ := spine_positive_neighbor hj hvb
    let k := old v
    have hvisible (z : windowSet (spineLayer old) d) (st : Option (Fin 4))
        (heq : z.val = (i, st.map fun l => (v,l))) : wireVisible k d st := by
      have h := z.property
      rw [heq] at h
      cases st <;> exact h
    have hrank (z : windowSet (spineLayer old) d) (st : Option (Fin 4))
        (heq : z.val = (i, st.map fun l => (v,l))) : rank z = wireRank k d st := by
      change spineRank old d z.val = _
      rw [heq]
      cases st <;> rfl
    have hd : d < 3 := by
      change (connectorLayer (old v) j).val = d ∨ (connectorLayer (old v) j).val = d+1 at hu
      have hlt := (connectorLayer (old v) j).isLt
      omega
    have heq := connector_pruning_check k ⟨d,hd⟩ (some j) a' b' hv hstepa hstepb hu
      (hvisible a a' ha) (hvisible b b' hb)
      (hrank a a' ha ▸ hla) (hrank b b' hb ▸ hlb)
    exact Subtype.ext (ha.trans (heq ▸ hb.symm))

private theorem walk_preserves_label {V A : Type} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (label : V → A)
    (he : ∀ ⦃u v⦄, G.Adj u v → label u = label v) :
    ∀ w ∈ p.support, label w = label u := by
  induction p with
  | nil => simp
  | cons h p ih =>
    intro w hw
    rcases List.mem_cons.mp hw with hw | hw
    · subst w
      rfl
    · exact (ih w hw).trans (he h).symm

private theorem spine_base_acyclic {V : Type} {H : SimpleGraph V} {m : ℕ}
    (old : V → Fin 3) (d : ℕ) (hH : (H.induce (windowSet old d)).IsAcyclic) :
    let W := (spineOfCopies H m).induce (windowSet (spineLayer old) d)
    let rank := fun v : windowSet (spineLayer (m := m) old) d => spineRank old d v.val
    (W.induce {v | rank v = 0}).IsAcyclic := by
  intro W rank
  classical
  let Z := W.induce {v | rank v = 0}
  let raw (v : {v | rank v = 0}) := v.val.val
  let label (v : {v | rank v = 0}) : Option (Fin m) :=
    if (raw v).2.isSome then some (raw v).1 else none
  have hstage (v : {v | rank v = 0}) {w : V} {j : Fin 4}
      (h : (raw v).2 = some (w,j)) : j = 0 := by
    have hv := v.property
    change spineRank old d (raw v) = 0 at hv
    rcases he : raw v with ⟨i,x⟩
    rw [he] at hv
    simp only [he] at h
    subst x
    exact (connectorRank_zero (old w) d j).mp hv
  have heLabel ⦃u v⦄ (h : Z.Adj u v) : label u = label v := by
    have h' : (spineOfCopies H m).Adj (raw u) (raw v) := h
    rcases h' with ⟨he,hab⟩ | ⟨hu,hv,_⟩
    · rcases hX : (raw u).2 with _ | x
      · rcases hY : (raw v).2 with _ | y
        · simp [label, hX, hY]
        · obtain ⟨w,j⟩ := y
          have hn := hstage v hY
          rw [hX,hY,hn] at hab
          exact ((by decide : (0 : Fin 4) ≠ 3) hab).elim
      · obtain ⟨w,j⟩ := x
        rcases hY : (raw v).2 with _ | y
        · have hn := hstage u hX
          rw [hX,hY,hn] at hab
          exact ((by decide : (0 : Fin 4) ≠ 3) hab).elim
        · simp [label,hX,hY,he]
    · simp [label,hu,hv]
  intro r p hcycle
  have hlabels (v : {v | rank v = 0}) (hv : v ∈ p.support) :
      label v = label r := walk_preserves_label p label heLabel v hv
  let fibre : Set {v | rank v = 0} := {v | label v = label r}
  have hf (v : {v | rank v = 0}) (hv : v ∈ p.support) : v ∈ fibre := hlabels v hv
  let p' := p.induce fibre hf
  have hp' : p'.IsCycle := by
    have hmap := p.map_induce (s := fibre) hf
    exact Walk.IsCycle.of_map (hmap.symm ▸ hcycle)
  by_cases hr : label r = none
  · have hnone (v : fibre) : (raw v.val).2 = none := by
      have hv : label v.val = label r := v.property
      rw [hr] at hv
      cases hX : (raw v.val).2 <;> simp [label,hX] at hv ⊢
    let f : Z.induce fibre →g pathGraph m := {
      toFun := fun v => (raw v.val).1
      map_rel' := by
        intro u v h
        have hab : (spineOfCopies H m).Adj (raw u.val) (raw v.val) := h
        rcases hab with ⟨_,h⟩ | ⟨_,_,h⟩
        · rw [hnone u, hnone v] at h
          exact h.elim
        · exact pathGraph_adj.mpr h
    }
    have hinj : Function.Injective f := by
      intro u v h
      apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext h ((hnone u).trans (hnone v).symm)
    exact isAcyclic_pathGraph m _ (hp'.map hinj)
  · obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp hr
    have hraw (v : fibre) : ∃ w : V, raw v.val = (i,some (w,0)) := by
      have hv : label v.val = label r := v.property
      rw [hi] at hv
      rcases hX : raw v.val with ⟨a,x⟩
      cases x with
      | none => simp [label, hX] at hv
      | some x =>
        obtain ⟨w,j⟩ := x
        have h' : a = i := by simpa [label, hX] using hv
        have hj : j = 0 := hstage v.val (w := w) (j := j) (by rw [hX])
        exact ⟨w, h' ▸ hj ▸ rfl⟩
    choose vertex vertex_eq using hraw
    have hgood (v : fibre) : vertex v ∈ windowSet old d := by
      have hv := v.val.val.property
      change (spineLayer old (raw v.val)).val = d ∨
        (spineLayer old (raw v.val)).val = d+1 at hv
      simpa [windowSet, vertex_eq v, spineLayer, connectorLayer] using hv
    let f : Z.induce fibre →g H.induce (windowSet old d) := {
      toFun := fun v => ⟨vertex v, hgood v⟩
      map_rel' := by
        intro u v h
        have hab : (spineOfCopies H m).Adj (raw u.val) (raw v.val) := h
        rw [vertex_eq u, vertex_eq v] at hab
        simpa [spineOfCopies,blockAdj] using hab
    }
    have hinj : Function.Injective f := by
      intro u v h
      have h' : vertex u = vertex v := congrArg Subtype.val h
      apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      exact (vertex_eq u).trans (h' ▸ (vertex_eq v).symm)
    exact hH _ (hp'.map hinj)

private theorem spine_window_isAcyclic {V : Type} [Finite V] {H : SimpleGraph V}
    {m : ℕ} (old : V → Fin 3) (d : ℕ) (hH : (H.induce (windowSet old d)).IsAcyclic) :
    ((spineOfCopies H m).induce (windowSet (spineLayer old) d)).IsAcyclic := by
  apply acyclic_of_pruning_rank (fun v => spineRank old d v.val)
  · exact spine_pruning_rank_unique old d
  · exact spine_base_acyclic old d hH

private def spineFamilyLayer : (n : ℕ) → spineVertex n → Fin 3
  | 0 => fun _ => 1
  | n+1 => spineLayer (spineFamilyLayer n)

private theorem spineFamily_layer (n : ℕ) :
    ∀ ⦃u v⦄, (spineFamily n).Adj u v →
       (spineFamilyLayer n u).val ≤ (spineFamilyLayer n v).val+1 ∧
       (spineFamilyLayer n v).val ≤ (spineFamilyLayer n u).val+1 := by
  induction n with
  | zero => intro u v _; simp [spineFamilyLayer]
  | succ n ih => intro u v h; exact spineLayer_step (spineFamilyLayer n) (fun _ _ h => ih h) h

/-- Every consecutive-layer window of the exhibited arbitrary layering
of the spine family is a forest. -/
theorem spineFamily_acyclic_windows (n d : ℕ) :
    ((spineFamily n).induce (windowSet (spineFamilyLayer n) d)).IsAcyclic := by
  induction n with
  | zero =>
    have : (⊤ : SimpleGraph Unit).IsAcyclic := IsAcyclic.of_card_le_two (by simp)
    exact this.induce _
  | succ n ih =>
    let := spineVertexFintype n
    exact spine_window_isAcyclic (spineFamilyLayer n) d ih

/-- An unstarred arbitrary-layer certificate follows the natural-index
recurrence of §1.2. -/
inductive LayTwoBound : {V : Type} → SimpleGraph V → ℕ → Prop
  | complete {V : Type} {G : SimpleGraph V} {d : ℕ}
      (hc : G = ⊤) (hcard : Nat.card V ≤ d) : LayTwoBound G d
  | components {V : Type} {G : SimpleGraph V} {d : ℕ} (hd : ¬ G.Connected)
      (sub : ∀ C : G.ConnectedComponent, LayTwoBound C.toSimpleGraph d) : LayTwoBound G d
  | delete {V : Type} {G : SimpleGraph V} {d : ℕ}
      (hc : G.Connected) (hn : G ≠ ⊤) (r : V)
      (sub : LayTwoBound (G.induce ({r}ᶜ : Set V)) d) : LayTwoBound G (d+1)
  | windows {V : Type} {G : SimpleGraph V} {d : ℕ}
      (hc : G.Connected) (hn : G ≠ ⊤) (label : V → ℕ)
      (hedge : ∀ ⦃u v⦄, G.Adj u v → label u ≤ label v+1 ∧ label v ≤ label u+1)
      (hproper : ∀ i : ℕ, {v | label v = i ∨ label v = i+1} ≠ Set.univ)
      (sub : ∀ i : ℕ, LayTwoBound (G.induce {v | label v = i ∨ label v = i+1}) d) :
      LayTwoBound G (d+1)

private theorem LayTwoBound.mono {V : Type} {G : SimpleGraph V} {d : ℕ}
    (h : LayTwoBound G d) : ∀ e, d ≤ e → LayTwoBound G e := by
  induction h with
  | complete hc hn => exact fun e he => .complete hc (hn.trans he)
  | components hd _ ih => exact fun e he => .components hd (fun C => ih C e he)
  | @delete V G d hc hn v _ ih =>
    intro e he
    cases e with
    | zero => omega
    | succ e => exact .delete hc hn v (ih e (by omega))
  | @windows V G d hc hn l hl hp _ ih =>
    intro e he
    cases e with
    | zero => omega
    | succ e => exact .windows hc hn l hl hp (fun i => ih i e (by omega))

private theorem layTwo_edgeless {V : Type} [Finite V] {G : SimpleGraph V} (hb : G = ⊥) :
    LayTwoBound G 1 := by
  by_cases hc : G.Connected
  · have hsub (u v : V) : u = v := by simpa [hb] using hc u v
    let : Subsingleton V := ⟨hsub⟩
    apply LayTwoBound.complete
    · ext u v
      simp [hb, hsub u v]
    · exact Finite.card_le_one_iff_subsingleton.mpr inferInstance
  · apply LayTwoBound.components hc
    intro C
    have hsub (u v : C) : u = v := by
      apply Subtype.ext
      have hu : G.connectedComponentMk u.val = C := u.property
      have hv : G.connectedComponentMk v.val = C := v.property
      simpa [hb] using ConnectedComponent.exact (hu.trans hv.symm)
    let : Subsingleton C := ⟨hsub⟩
    refine .complete ?_ ?_
    · ext u v
      exact iff_of_false (fun ha => ha.ne (hsub u v)) (by simp [hsub u v])
    · exact Finite.card_le_one_iff_subsingleton.mpr inferInstance

private theorem walk_preserves_invariant {V : Type} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (P : V → Prop) (hs : ∀ ⦃a b⦄, G.Adj a b → P a → P b)
    (hu : P u) : P v := by
  induction p with
  | nil => exact hu
  | cons h p ih => exact ih (hs h hu)

private theorem complete_cut_order {V : Type} [Finite V] {G : SimpleGraph V}
    (hc : G = ⊤) (low : V → Bool)
    (hside : ∀ ⦃u v⦄, G.Adj u v → low u ≠ low v) : Nat.card V ≤ 2 := by
  have hf : Function.Injective low := fun a b hab => by
    by_contra hne
    exact hside (hc.symm ▸ (top_adj _ _).mpr hne) hab
  simpa using Nat.card_le_card_of_injective low hf

private theorem star_forest_bound {V : Type} [Finite V] {G : SimpleGraph V}
    (low : V → Bool)
    (hside : ∀ ⦃u v⦄, G.Adj u v → low u ≠ low v)
    (hunique : ∀ ⦃v a b⦄, low a = true → low b = true → G.Adj v a → G.Adj v b → a = b) :
    LayTwoBound G 2 := by
  have hcon {W : Type} [Finite W] {H : SimpleGraph W} (low : W → Bool)
      (hside : ∀ ⦃u v⦄, H.Adj u v → low u ≠ low v)
      (hunique : ∀ ⦃v a b⦄, low a = true → low b = true → H.Adj v a → H.Adj v b → a = b)
      (hc : H.Connected) : LayTwoBound H 2 := by
    by_cases hcomp : H = ⊤
    · exact .complete hcomp (complete_cut_order hcomp low (fun _ _ h => hside h))
    by_cases hl : ∃ r, low r = true
    · obtain ⟨r, hr⟩ := hl
      have hstar (a : W) : a = r ∨ H.Adj r a := by
        obtain ⟨p⟩ := hc r a
        apply walk_preserves_invariant p (fun a => a = r ∨ H.Adj r a) ?_ (Or.inl rfl)
        intro u v huv hu
        rcases hu with rfl | hu
        · exact Or.inr huv
        · have hlow (x : W) (hx : H.Adj u x) : low x = true := by
            have hn := hside hu
            have hn' := hside hx
            cases h1 : low u <;> cases h2 : low x <;> simp_all
          exact Or.inl (hunique (hlow v huv) hr huv hu.symm)
      apply LayTwoBound.delete hc hcomp r
      apply layTwo_edgeless
      ext a b
      simp only [bot_adj, iff_false]
      intro hab
      have h1 := (hstar a.val).resolve_left a.property
      have h2 := (hstar b.val).resolve_left b.property
      have h3 := hside h1
      have h4 := hside h2
      have h5 := hside (show H.Adj a.val b.val from hab)
      cases h6 : low a.val <;> cases h7 : low b.val <;> simp_all
    · refine LayTwoBound.mono (d := 1) ?_ 2 (by decide)
      apply layTwo_edgeless
      ext a b
      simp only [bot_adj, iff_false]
      intro hab
      have he (a : W) : low a = false := by
        cases h : low a
        · rfl
        · exact (hl ⟨a,h⟩).elim
      exact hside hab ((he a).trans (he b).symm)
  by_cases hc : G.Connected
  · exact hcon low (fun _ _ h => hside h) (fun _ _ _ h1 h2 h3 h4 => hunique h1 h2 h3 h4) hc
  · refine .components hc fun C =>
      hcon (fun v => low v.val) (fun _ _ h => hside h)
        (fun _ _ _ h1 h2 h3 h4 => Subtype.ext (hunique h1 h2 h3 h4))
        C.connected_toSimpleGraph

private theorem tree_unique_predecessor {V : Type} {T : SimpleGraph V} (hT : T.IsTree)
    {r v a b : V} (ha : T.Adj a v) (hb : T.Adj b v)
    (ha' : T.dist r a+1 = T.dist r v) (hb' : T.dist r b+1 = T.dist r v) :
    a = b := by
  obtain ⟨p,hp⟩ := hT.connected.exists_walk_length_eq_dist r a
  obtain ⟨q,hq⟩ := hT.connected.exists_walk_length_eq_dist r b
  have hpa : (p.concat ha).IsPath := (p.concat ha).isPath_of_length_eq_dist (by
    rwa [Walk.length_concat, hp])
  have hpb : (q.concat hb).IsPath := (q.concat hb).isPath_of_length_eq_dist (by
    rwa [Walk.length_concat, hq])
  have heq := (hT.existsUnique_path r v).unique hpa hpb
  simpa using congrArg Walk.penultimate heq

private theorem tree_window_bound {V : Type} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) (i : ℕ) :
    LayTwoBound (T.induce {v | T.dist r v = i ∨ T.dist r v = i+1}) 2 := by
  let S : Set V := {v | T.dist r v = i ∨ T.dist r v = i+1}
  let low (v : S) := decide (T.dist r v.val = i)
  have hV (v : S) : T.dist r v.val = i ∨ T.dist r v.val = i+1 := v.property
  apply star_forest_bound (G := T.induce S) low
  · intro u v h
    have hadd := hT.dist_eq_dist_add_one_of_adj r (show T.Adj u.val v.val from h)
    have h1 := hV u
    have h2 := hV v
    intro he
    simp only [low, decide_eq_decide] at he
    omega
  · intro v a b ha hb h1 h2
    have hda : T.dist r a.val = i := of_decide_eq_true ha
    have hdb : T.dist r b.val = i := of_decide_eq_true hb
    have hV' := hV v
    have hadd := hT.dist_eq_dist_add_one_of_adj r (show T.Adj v.val a.val from h1)
    exact Subtype.ext (tree_unique_predecessor hT (r := r)
      (show T.Adj v.val a.val from h1).symm
      (show T.Adj v.val b.val from h2).symm (by omega) (by omega))

private theorem layTwo_of_tree {V : Type} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) : LayTwoBound T 3 := by
  obtain ⟨r⟩ := hT.connected.nonempty
  by_cases hall : ∃ i : ℕ, {v | T.dist r v = i ∨ T.dist r v = i+1} = Set.univ
  · obtain ⟨i,hi⟩ := hall
    -- Relabel the full window back by using its two-level coloring.
    let low (v : V) := decide (T.dist r v = i)
    have hV (v : V) : T.dist r v = i ∨ T.dist r v = i+1 := by
      have hh : v ∈ {w | T.dist r w = i ∨ T.dist r w = i+1} := hi.symm ▸ Set.mem_univ _
      exact hh
    refine LayTwoBound.mono (d := 2) ?_ 3 (by decide)
    apply star_forest_bound low
    · intro u v h
      have hadd := hT.dist_eq_dist_add_one_of_adj r h
      have h1 := hV u
      have h2 := hV v
      intro he
      simp only [low, decide_eq_decide] at he
      omega
    · intro v a b ha hb h1 h2
      have hda : T.dist r a = i := of_decide_eq_true ha
      have hdb : T.dist r b = i := of_decide_eq_true hb
      have hV' := hV v
      have hadd := hT.dist_eq_dist_add_one_of_adj r h1
      exact tree_unique_predecessor hT (r := r) h1.symm h2.symm (by omega) (by omega)
  · have hnc : T ≠ ⊤ := by
      intro he
      apply hall
      refine ⟨0, ?_⟩
      ext v
      refine ⟨fun _ => Set.mem_univ _, fun _ => ?_⟩
      by_cases hv : r = v
      · subst v
        exact Or.inl (SimpleGraph.dist_self)
      · exact Or.inr (dist_eq_one_iff_adj.mpr (he.symm ▸ (top_adj _ _).mpr hv))
    refine .windows hT.connected hnc (T.dist r) (fun _ _ h => ?_) ?_ (tree_window_bound hT r)
    · obtain hh | hh := hT.dist_eq_dist_add_one_of_adj r h <;> omega
    · exact fun i h => hall ⟨i,h⟩

/-- Forests have unstarred two-layer depth at most three. -/
theorem layTwo_of_forest {V : Type} [Finite V] {G : SimpleGraph V} (h : G.IsAcyclic) :
    LayTwoBound G 3 := by
  by_cases hc : G.Connected
  · exact layTwo_of_tree ⟨hc,h⟩
  · exact .components hc (fun C => layTwo_of_tree (h.isTree_connectedComponent C))

private theorem spineFamily_layTwo (n : ℕ) : LayTwoBound (spineFamily n) 4 := by
  let := spineVertexFintype n
  cases n with
  | zero => exact .complete rfl (by change Nat.card Unit ≤ 4; simp)
  | succ n =>
    let G := spineFamily (n+1)
    let m := 2^(n+1)-1
    let label (v : spineVertex (n+1)) := (spineFamilyLayer (n+1) v).val
    have hm : 0 < m := by
      have hp : 0 < (2 : ℕ)^n := pow_pos (by decide) _
      dsimp [m]
      rw [pow_succ]
      omega
    obtain ⟨v⟩ := (spineFamily_connected n).nonempty
    let j : Fin m := ⟨0,hm⟩
    have hnc : G ≠ ⊤ := by
      intro he
      let a : spineVertex (n+1) := (j, none)
      let b : spineVertex (n+1) := (j, some (v,0))
      have hn : a ≠ b := by
        intro h
        have hh := congrArg (fun x : Fin m × Option (spineVertex n × Fin 4) => x.2) h
        change none = some (v, (0 : Fin 4)) at hh
        contradiction
      have ha : G.Adj a b := he.symm ▸ (top_adj _ _).mpr hn
      change (j = j ∧ (0 : Fin 4) = 3) ∨
        (none = (none : Option (spineVertex n × Fin 4)) ∧ some (v, (0 : Fin 4)) = none ∧
         (j.val+1 = j.val ∨ j.val+1 = j.val)) at ha
      simp at ha
    have hp (i : ℕ) : {w | label w = i ∨ label w = i+1} ≠ Set.univ := by
      intro he
      have hA (k : Fin 4) : label (j,some (v,k)) = i ∨ label (j,some (v,k)) = i+1 := by
        change (j,some (v,k)) ∈ {w | label w = i ∨ label w = i+1}
        rw [he]
        trivial
      have h1 := hA 1
      have h3 := hA 3
      change (connectorLayer (spineFamilyLayer n v) 1).val = i ∨
        (connectorLayer (spineFamilyLayer n v) 1).val = i+1 at h1
      change (connectorLayer (spineFamilyLayer n v) 3).val = i ∨
        (connectorLayer (spineFamilyLayer n v) 3).val = i+1 at h3
      generalize spineFamilyLayer n v = k at h1 h3
      fin_cases k <;> simp [connectorLayer] at h1 h3 <;> omega
    exact .windows (spineFamily_connected (n+1)) hnc label
      (fun _ _ h => spineFamily_layer _ h) hp
      (fun i => layTwo_of_forest (spineFamily_acyclic_windows (n+1) i))

/-- A single family bounds the stronger unstarred layering parameter
and has unbounded starred BFS depth. -/
theorem spine_strong_separation :
    ∀ d : ℕ, ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ LayTwoBound G 4 ∧ ¬ BfsTwoStarLE G d := by
  intro d
  exact ⟨spineVertex (d+1), spineVertexFintype _, spineFamily (d+1),
    spineFamily_connected _, spineFamily_layTwo _,
    spineFamily_bfs_unbounded _ d (Nat.lt_add_one _)⟩

/-- The arbitrary-layer rules with complete graphs at budget zero. -/
inductive LayTwoStarBound : {V : Type} → SimpleGraph V → ℕ → Prop
  | complete {V : Type} {G : SimpleGraph V} {d : ℕ} (hc : G = ⊤) : LayTwoStarBound G d
  | components {V : Type} {G : SimpleGraph V} {d : ℕ} (hd : ¬ G.Connected)
      (sub : ∀ C : G.ConnectedComponent, LayTwoStarBound C.toSimpleGraph d) :
      LayTwoStarBound G d
  | delete {V : Type} {G : SimpleGraph V} {d : ℕ}
      (hc : G.Connected) (hn : G ≠ ⊤) (r : V)
      (sub : LayTwoStarBound (G.induce ({r}ᶜ : Set V)) d) : LayTwoStarBound G (d+1)
  | windows {V : Type} {G : SimpleGraph V} {d : ℕ}
      (hc : G.Connected) (hn : G ≠ ⊤) (label : V → ℕ)
      (hedge : ∀ ⦃u v⦄, G.Adj u v → label u ≤ label v+1 ∧ label v ≤ label u+1)
      (hproper : ∀ i : ℕ, {v | label v = i ∨ label v = i+1} ≠ Set.univ)
      (sub : ∀ i : ℕ, LayTwoStarBound (G.induce {v | label v = i ∨ label v = i+1}) d) :
      LayTwoStarBound G (d+1)

/-- The BFS rules with complete graphs at their order. -/
inductive BfsTwoLE : {V : Type} → SimpleGraph V → ℕ → Prop
  | complete {V : Type} {G : SimpleGraph V} {d : ℕ}
      (h : G = ⊤) (hcard : Nat.card V ≤ d) : BfsTwoLE G d
  | components {V : Type} {G : SimpleGraph V} {d : ℕ}
      (h : ¬ G.Connected) (sub : ∀ C : G.ConnectedComponent, BfsTwoLE C.toSimpleGraph d) :
      BfsTwoLE G d
  | delete {V : Type} {G : SimpleGraph V} {d : ℕ}
      (hc : G.Connected) (hn : G ≠ ⊤) (v : V)
      (sub : BfsTwoLE (G.induce ({v}ᶜ : Set V)) d) : BfsTwoLE G (d+1)
  | windows {V : Type} {G : SimpleGraph V} {d : ℕ}
      (hc : G.Connected) (hn : G ≠ ⊤) (v : V)
      (proper : ∀ i : ℕ, {u | G.dist v u = i ∨ G.dist v u = i+1} ≠ Set.univ)
      (sub : ∀ i : ℕ, BfsTwoLE (G.induce {u | G.dist v u = i ∨ G.dist v u = i+1}) d) :
      BfsTwoLE G (d+1)

theorem LayTwoBound.starred {V : Type} {G : SimpleGraph V} {d : ℕ}
    (h : LayTwoBound G d) : LayTwoStarBound G d := by
  induction h with
  | complete h _ => exact .complete h
  | components hd _ ih => exact .components hd ih
  | delete hc hn v _ ih => exact .delete hc hn v ih
  | windows hc hn l hl hp _ ih => exact .windows hc hn l hl hp ih

theorem BfsTwoLE.starred {V : Type} {G : SimpleGraph V} {d : ℕ}
    (h : BfsTwoLE G d) : BfsTwoStarLE G d := by
  induction h with
  | complete h _ => exact .complete h
  | components hd _ ih => exact .components hd ih
  | delete hc hn v _ ih => exact .delete hc hn v ih
  | windows hc hn v hp _ ih => exact .windows hc hn v hp ih

theorem BfsTwoStarLE.mono {V : Type} {G : SimpleGraph V} {d : ℕ}
    (h : BfsTwoStarLE G d) : ∀ e, d ≤ e → BfsTwoStarLE G e := by
  induction h with
  | complete h => exact fun _ _ => .complete h
  | components hd _ ih => exact fun e he => .components hd (fun C => ih C e he)
  | @delete V G d hc hn v _ ih =>
    intro e he
    cases e with
    | zero => omega
    | succ e => exact .delete hc hn v (ih e (by omega))
  | @windows V G d hc hn v hp _ ih =>
    intro e he
    cases e with
    | zero => omega
    | succ e => exact .windows hc hn v hp (fun i => ih i e (by omega))

/-- The least admissible certificate budget represents the numerical
arbitrary-layer parameter used in Figure 5. -/
def IsLayTwoValue {V : Type} (G : SimpleGraph V) (d : ℕ) : Prop :=
  LayTwoBound G d ∧ ∀ e < d, ¬ LayTwoBound G e

/-- The least admissible starred arbitrary-layer certificate budget. -/
def IsLayTwoStarValue {V : Type} (G : SimpleGraph V) (d : ℕ) : Prop :=
  LayTwoStarBound G d ∧ ∀ e < d, ¬ LayTwoStarBound G e

private theorem exactBudget_le {P : ℕ → Prop} (h : P 4) :
    ∃ d ≤ 4, P d ∧ ∀ e < d, ¬ P e := by
  classical
  have hex : ∃ d, P d := ⟨4,h⟩
  exact ⟨Nat.find hex, Nat.find_min' hex h, Nat.find_spec hex, fun _ he => Nat.find_min hex he⟩

/-- Neither reverse arrow in Figure 5 holds, even on connected graphs.
The function is evaluated at the exact layering parameter and can be
arbitrary, including nonmonotone functions. -/
def wishpool_target_prop : Prop :=
    (∀ f : ℕ → ℕ, ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (d : ℕ),
      G.Connected ∧ IsLayTwoValue G d ∧ ¬ BfsTwoLE G (f d)) ∧
    (∀ f : ℕ → ℕ, ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (d : ℕ),
      G.Connected ∧ IsLayTwoStarValue G d ∧ ¬ BfsTwoStarLE G (f d))

theorem wishpool_target_verified : wishpool_target_prop := by
  classical
  constructor
  · intro f
    let b := ∑ i ∈ Finset.range 5, f i
    obtain ⟨V, hV, G, hc, hL, hB⟩ := spine_strong_separation b
    obtain ⟨d, hd, hv⟩ := exactBudget_le hL
    have hb : f d ≤ b := Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
    exact ⟨V, hV, G, d, hc, hv, fun h => hB (h.starred.mono b hb)⟩
  · intro f
    let b := ∑ i ∈ Finset.range 5, f i
    obtain ⟨V, hV, G, hc, hL, hB⟩ := spine_strong_separation b
    obtain ⟨d, hd, hv⟩ := exactBudget_le hL.starred
    have hb : f d ≤ b := Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
    exact ⟨V, hV, G, d, hc, hv, fun h => hB (h.mono b hb)⟩
