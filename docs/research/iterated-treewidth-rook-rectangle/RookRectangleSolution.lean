import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite

open SimpleGraph
open scoped BigOperators

/-- The tree-decomposition conditions of Section 1.1, with a finite index tree. -/
def isFiniteTreeDecomposition {V : Type} (G : SimpleGraph V)
    {m : ℕ} (tree : SimpleGraph (Fin m)) (bag : Fin m → Set V) : Prop :=
  tree.IsTree ∧
    (∀ ⦃u v⦄, G.Adj u v → ∃ x, u ∈ bag x ∧ v ∈ bag x) ∧
    (∀ v, (tree.induce {x | v ∈ bag x}).Connected)

/-- A path in a tree with endpoints in a connected induced subtree stays there. -/
theorem tree_path_in_connected_induce {W : Type} {T : SimpleGraph W}
    (hT : T.IsTree) {s : Set W} (hs : (T.induce s).Connected)
    {u v : W} (hu : u ∈ s) (hv : v ∈ s) (p : T.Walk u v) (hp : p.IsPath) :
    ∀ x ∈ p.support, x ∈ s := by
  obtain ⟨q, hq⟩ := hs.exists_isPath ⟨u, hu⟩ ⟨v, hv⟩
  let f := (SimpleGraph.Embedding.induce (G := T) s).toHom
  have hq' : (q.map f).IsPath :=
    hq.map (SimpleGraph.Embedding.induce (G := T) s).injective
  have heq : p = q.map f := (hT.existsUnique_path u v).unique hp hq'
  intro x hx
  have hx' : x ∈ (q.map f).support := heq ▸ hx
  obtain ⟨y, _, hy⟩ := List.mem_map.mp (Walk.support_map f q ▸ hx')
  exact hy ▸ y.property

/-- Restricting a decomposition to a finite witness subtree preserves
all vertex and edge occurrences and copies every retained bag literally. -/
theorem exists_finite_restriction {V W : Type} [Finite V]
    {G : SimpleGraph V} {T : SimpleGraph W} (bag : W → Set V)
    (hT : T.IsTree)
    (he : ∀ ⦃u v⦄, G.Adj u v → ∃ x, u ∈ bag x ∧ v ∈ bag x)
    (hv : ∀ v, (T.induce {x | v ∈ bag x}).Connected) :
    ∃ s : Finset W, (T.induce (s : Set W)).IsTree ∧
      (∀ ⦃u v⦄, G.Adj u v → ∃ x : (s : Set W), u ∈ bag x ∧ v ∈ bag x) ∧
      (∀ v, ((T.induce (s : Set W)).induce {x : (s : Set W) | v ∈ bag x}).Connected) := by
  classical
  let := Fintype.ofFinite V
  let root : W := Classical.choice hT.connected.nonempty
  have hvertex : ∀ v : V, ∃ x, v ∈ bag x := by
    intro v
    obtain ⟨x⟩ := (hv v).nonempty
    exact ⟨x.val, x.property⟩
  choose fv hfv using hvertex
  have hedge : ∀ uv : V × V, ∃ x, G.Adj uv.1 uv.2 → uv.1 ∈ bag x ∧ uv.2 ∈ bag x := by
    intro uv
    by_cases hh : G.Adj uv.1 uv.2
    · obtain ⟨x, hx⟩ := he hh
      exact ⟨x, fun _ => hx⟩
    · exact ⟨root, fun h => (hh h).elim⟩
  choose fe hfe using hedge
  let witnesses : Finset W := insert root (Finset.univ.image fv ∪ Finset.univ.image fe)
  have hnonempty : witnesses.Nonempty := ⟨root, Finset.mem_insert_self ..⟩
  obtain ⟨s, hsub, hs⟩ := T.extend_finset_to_connected hT.connected.preconnected hnonempty
  have hfvs (v : V) : fv v ∈ s := hsub (by simp [witnesses])
  have hfes (u v : V) : fe (u,v) ∈ s := hsub (by simp [witnesses])
  refine ⟨s, ⟨hs, hT.isAcyclic.induce _⟩, ?_, ?_⟩
  · intro u v huv
    exact ⟨⟨fe (u,v), hfes u v⟩, hfe (u,v) huv⟩
  · intro v
    let : Nonempty {x : (s : Set W) | v ∈ bag x} := ⟨⟨⟨fv v, hfvs v⟩, hfv v⟩⟩
    constructor
    intro a b
    obtain ⟨p, hp⟩ := hs.exists_isPath a.val b.val
    let f := (SimpleGraph.Embedding.induce (G := T) (s : Set W)).toHom
    have hp' : (p.map f).IsPath :=
      hp.map (SimpleGraph.Embedding.induce (G := T) (s : Set W)).injective
    have hstay : ∀ x ∈ (p.map f).support, v ∈ bag x :=
      tree_path_in_connected_induce hT (hv v) a.property b.property (p.map f) hp'
    have hstay' : ∀ x ∈ p.support, x ∈ {x : (s : Set W) | v ∈ bag x} := by
      intro x hx
      apply hstay x
      rw [Walk.support_map f p]
      exact List.mem_map_of_mem hx
    exact ⟨p.induce _ hstay'⟩
/-- A subset whose weight first reaches a threshold, if every summand is small. -/
private theorem exists_sum_between {α : Type} [DecidableEq α] (s : Finset α)
    (w : α → ℕ) (k : ℕ) (hk : 0 < k) (htotal : k ≤ ∑ a ∈ s, w a)
    (hsmall : ∀ a ∈ s, w a < k) :
    ∃ t ⊆ s, k ≤ ∑ a ∈ t, w a ∧ ∑ a ∈ t, w a ≤ 2 * (k-1) := by
  induction s using Finset.induction_on with
  | empty => simp at htotal; omega
  | @insert a s ha ih =>
    by_cases hs : k ≤ ∑ b ∈ s, w b
    · obtain ⟨t, hts, hlow, hhigh⟩ :=
        ih hs (fun b hb => hsmall b (Finset.mem_insert_of_mem hb))
      exact ⟨t, hts.trans (Finset.subset_insert ..), hlow, hhigh⟩
    · have hwa := hsmall a (Finset.mem_insert_self ..)
      refine ⟨insert a s, Finset.Subset.rfl, htotal, ?_⟩
      rw [Finset.sum_insert ha]
      omega

private theorem card_filter_fiber_sum {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
    (f : α → β) (s : Finset β) :
    (Finset.univ.filter fun a => f a ∈ s).card =
      ∑ b ∈ s, (Finset.univ.filter fun a => f a = b).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    rw [Finset.sum_insert hb, ← ih, ← Finset.card_union_of_disjoint]
    · congr 1
      ext a
      simp
    · refine Finset.disjoint_left.mpr ?_
      intro a ha has
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha has
      exact hb (ha ▸ has)

/-- Cut the branches at a centroid with two families of equally many labels.
A rectangle follows from the branch counts alone. -/
private theorem rectangle_from_balanced_branches {D : Type} [Fintype D] [DecidableEq D]
    {n : ℕ} (hn : 0 < n) (row col : Fin n → Option D)
    (B : Set (Fin n × Fin n))
    (hcut : ∀ i j, row i = none ∨ col j = none ∨ row i ≠ col j → (i,j) ∈ B)
    (hbalanced : ∀ d : D,
      (Finset.univ.filter fun i => row i = some d).card +
      (Finset.univ.filter fun j => col j = some d).card ≤ n) :
    ∃ r c : Finset (Fin n), (n+2)/3 ≤ r.card ∧ (n+2)/3 ≤ c.card ∧
      ∀ i ∈ r, ∀ j ∈ c, (i,j) ∈ B := by
  classical
  let k := (n+2)/3
  have hk : 0 < k := by dsimp [k]; omega
  have hnk : 3 * k ≤ n + 2 := by dsimp [k]; omega
  have hbound : 2 * k - 1 ≤ n := by dsimp [k]; omega
  let inBranch (direction : Fin n → Option D) (s : Finset D) : Finset (Fin n) :=
    Finset.univ.filter fun i => ∃ d ∈ s, direction i = some d
  let outside (direction : Fin n → Option D) (s : Finset D) : Finset (Fin n) :=
    Finset.univ \ inBranch direction s
  have hcards (direction : Fin n → Option D) (s : Finset D) :
      (outside direction s).card + (inBranch direction s).card = n := by
    calc
      _ = (Finset.univ : Finset (Fin n)).card :=
        Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
      _ = n := by simp
  have hcut' (s : Finset D) :
      (∀ i ∈ inBranch row s, ∀ j ∈ outside col s, (i,j) ∈ B) ∧
      (∀ i ∈ outside row s, ∀ j ∈ inBranch col s, (i,j) ∈ B) := by
    constructor
    · intro i hi j hj
      obtain ⟨d, hd, hrow⟩ := (Finset.mem_filter.mp hi).2
      apply hcut i j (Or.inr (Or.inr ?_))
      intro h
      exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ⟨d, hd, h ▸ hrow⟩⟩)
    · intro i hi j hj
      obtain ⟨d, hd, hcol⟩ := (Finset.mem_filter.mp hj).2
      apply hcut i j (Or.inr (Or.inr ?_))
      intro h
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ⟨d, hd, h.symm ▸ hcol⟩⟩)
  let rWeight (d : D) := (Finset.univ.filter fun i => row i = some d).card
  by_cases hex : ∃ d, k ≤ rWeight d
  · obtain ⟨d, hd⟩ := hex
    have hr : (inBranch row {d}).card = rWeight d := by simp [inBranch, rWeight]
    have hc : (inBranch col {d}).card = (Finset.univ.filter fun i => col i = some d).card := by
      simp [inBranch]
    have hco := hcards col {d}
    rw [hc] at hco
    have hbal := hbalanced d
    change k ≤ (Finset.univ.filter fun i => row i = some d).card at hd
    refine ⟨inBranch row {d}, outside col {d}, ?_, by omega, (hcut' {d}).1⟩
    simpa [hr, rWeight] using hd
  · push Not at hex
    by_cases htotal : k ≤ (inBranch row Finset.univ).card
    · have hsum (s : Finset D) :
          (inBranch row s).card = ∑ d ∈ s, rWeight d := by
        let ss := s.image some
        have hs : inBranch row s = Finset.univ.filter (fun i => row i ∈ ss) := by
          ext i
          simp only [inBranch, ss, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun ⟨d, hd, h⟩ => ⟨d, hd, h.symm⟩,
            fun ⟨d, hd, h⟩ => ⟨d, hd, h.symm⟩⟩
        rw [hs, card_filter_fiber_sum]
        exact Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)
      obtain ⟨s, _, hlow, hhigh⟩ := exists_sum_between Finset.univ rWeight k hk
        (hsum _ ▸ htotal) (fun d _ => hex d)
      rw [← hsum s] at hlow hhigh
      by_cases hc : k ≤ (outside col s).card
      · exact ⟨inBranch row s, outside col s, hlow, hc, (hcut' s).1⟩
      · have hr := hcards row s
        have hco := hcards col s
        refine ⟨outside row s, inBranch col s, ?_, by omega, (hcut' s).2⟩
        omega
    · have hcards' := hcards row Finset.univ
      refine ⟨outside row Finset.univ, Finset.univ, by omega, by simp; omega, ?_⟩
      intro i hi j _
      apply hcut i j (Or.inl ?_)
      by_contra h
      obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp h
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ⟨d, Finset.mem_univ _, hd⟩⟩)

private noncomputable def treePath {V : Type} {T : SimpleGraph V}
    (hT : T.IsTree) (x y : V) : T.Walk x y :=
  Classical.choose (hT.connected.exists_path_of_dist x y)

private theorem treePath_isPath {V : Type} {T : SimpleGraph V}
    (hT : T.IsTree) (x y : V) : (treePath hT x y).IsPath :=
  (Classical.choose_spec (hT.connected.exists_path_of_dist x y)).1

private theorem treePath_length {V : Type} {T : SimpleGraph V}
    (hT : T.IsTree) (x y : V) : (treePath hT x y).length = T.dist x y :=
  (Classical.choose_spec (hT.connected.exists_path_of_dist x y)).2

private noncomputable def branch {V : Type} {T : SimpleGraph V}
    (hT : T.IsTree) (x y : V) : Option V := by
  classical
  exact if y = x then none else some (treePath hT x y).snd

private theorem branch_eq_some_iff {V : Type} {T : SimpleGraph V}
    (hT : T.IsTree) {x y a : V} (hadj : T.Adj x a) :
    branch hT x y = some a ↔ a ∈ (treePath hT x y).support := by
  classical
  by_cases hy : y = x
  · subst y
    have hnil : treePath hT x x = .nil :=
      (hT.existsUnique_path x x).unique (treePath_isPath hT x x) Walk.IsPath.nil
    simp [branch, hnil, hadj.ne.symm]
  · have hs : (treePath hT x y).snd ∈ (treePath hT x y).support :=
      (treePath hT x y).getVert_mem_support 1
    simp only [branch, hy, ite_false, Option.some.injEq]
    exact ⟨fun hsnd => hsnd ▸ hs, fun hsupp =>
      (hT.isAcyclic.eq_snd_of_adj_start (treePath_isPath hT x y) hadj hsupp).symm⟩

private theorem dist_step {V : Type} {T : SimpleGraph V}
    (hT : T.IsTree) {x a : V} (hadj : T.Adj x a) (y : V) :
    (by classical
        exact if branch hT x y = some a
    then T.dist a y + 1 = T.dist x y
        else T.dist a y = T.dist x y + 1) := by
  classical
  let p := treePath hT x y
  by_cases h : branch hT x y = some a
  · rw [ite_eq_left h]
    have hs := (branch_eq_some_iff hT hadj).mp h
    have hsplit := p.take_spec hs
    have hhead : p.takeUntil a hs = .cons hadj .nil :=
      (hT.existsUnique_path x a).unique ((treePath_isPath hT x y).takeUntil hs)
        (Walk.IsPath.nil.cons (by simpa using hadj.ne))
    have htail : p.dropUntil a hs = treePath hT a y :=
      (hT.existsUnique_path a y).unique ((treePath_isPath hT x y).dropUntil hs)
        (treePath_isPath hT a y)
    have hlen := congrArg Walk.length hsplit
    simp only [Walk.length_append, hhead, htail, Walk.length_cons, Walk.length_nil,
      treePath_length, zero_add] at hlen
    change 1 + T.dist a y = p.length at hlen
    unfold p at hlen
    rw [treePath_length] at hlen
    omega
  · rw [ite_eq_right h]
    have hnot : a ∉ p.support := fun hm => h ((branch_eq_some_iff hT hadj).mpr hm)
    have hcons : p.cons hadj.symm = treePath hT a y :=
      (hT.existsUnique_path a y).unique ((treePath_isPath hT x y).cons hnot)
        (treePath_isPath hT a y)
    have hlen := congrArg Walk.length hcons
    simp only [Walk.length_cons, treePath_length] at hlen
    unfold p at hlen
    rw [treePath_length] at hlen
    exact hlen.symm

private theorem root_mem_path_of_separation {V : Type} {T : SimpleGraph V}
    (hT : T.IsTree) {x a b : V}
    (h : branch hT x a = none ∨ branch hT x b = none ∨ branch hT x a ≠ branch hT x b) :
    x ∈ (treePath hT a b).support := by
  classical
  by_cases ha : a = x
  · subst a
    exact Walk.start_mem_support _
  by_cases hb : b = x
  · subst b
    exact Walk.end_mem_support _
  let p := treePath hT x a
  let q := treePath hT x b
  have hp : p.IsPath := treePath_isPath hT x a
  have hq : q.IsPath := treePath_isPath hT x b
  have hneq : p.snd ≠ q.snd := by simpa [branch, ha, hb, p, q] using h
  have hdisjoint : p.reverse.support.Disjoint q.support.tail := by
    intro z hz hzq
    have hzq' : z ∈ q.support := List.mem_of_mem_tail hzq
    have hzx : z ≠ x := by
      intro hzx
      subst z
      exact (List.nodup_cons.mp (q.cons_tail_support ▸ hq.support_nodup)).1 hzq
    have hzp : z ∈ p.support := by simpa only [Walk.support_reverse, List.mem_reverse] using hz
    have heq : p.takeUntil z hzp = q.takeUntil z hzq' :=
      (hT.existsUnique_path x z).unique (hp.takeUntil hzp) (hq.takeUntil hzq')
    have hfirst := congrArg Walk.snd heq
    rw [Walk.snd_takeUntil hzx, Walk.snd_takeUntil hzx] at hfirst
    exact hneq hfirst
  have hconcat : (p.reverse.append q).IsPath :=
    (Walk.isPath_append p.reverse q).mpr ⟨hp.reverse, hq.tail, hdisjoint⟩
  have heq : treePath hT a b = p.reverse.append q :=
    (hT.existsUnique_path a b).unique (treePath_isPath hT a b) hconcat
  rw [heq, Walk.mem_support_append_iff]
  exact Or.inr (Walk.start_mem_support q)

private theorem sum_dist_step {V : Type} {T : SimpleGraph V} {I : Type} [Fintype I]
    (hT : T.IsTree) {x a : V} (hadj : T.Adj x a) (w : I → V) :
    (by classical
        exact (∑ i, T.dist a (w i)) +
          2 * (Finset.univ.filter (fun i => branch hT x (w i) = some a)).card =
          (∑ i, T.dist x (w i)) + Fintype.card I) := by
  classical
  let p (i : I) := branch hT x (w i) = some a
  have hp (i : I) :
      T.dist a (w i) + 2 * (if p i then 1 else 0) = T.dist x (w i) + 1 := by
    have h := dist_step hT hadj (w i)
    change (if p i then _ else _) at h
    by_cases hpi : p i <;> simp [hpi] at h ⊢ <;> omega
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hp i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  simpa [p] using hsum

private theorem exists_balanced_branches {V : Type} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {n : ℕ} (r c : Fin n → V) :
    (by classical
        exact ∃ x, ∀ a,
          (Finset.univ.filter fun i => branch hT x (r i) = some a).card +
          (Finset.univ.filter fun i => branch hT x (c i) = some a).card ≤ n) := by
  classical
  let δ (x : V) := (∑ i, T.dist x (r i)) + ∑ i, T.dist x (c i)
  obtain ⟨u⟩ := hT.connected.nonempty
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ
    (fun v => OrderDual.toDual (δ v)) ⟨u, Finset.mem_univ _⟩
  refine ⟨x, fun a => ?_⟩
  by_cases ha : T.Adj x a
  · have h₁ := sum_dist_step hT ha r
    have h₂ := sum_dist_step hT ha c
    have hmin : δ x ≤ δ a := hx a (Finset.mem_univ _)
    simp only [Fintype.card_fin] at h₁ h₂
    dsimp [δ] at hmin
    omega
  · have hbranch (y : V) : branch hT x y ≠ some a := by
      intro hy
      by_cases hy' : y = x
      · simp [branch, hy'] at hy
      · have heq : (treePath hT x y).snd = a := by simpa [branch, hy'] using hy
        exact ha (heq ▸ (Walk.adj_snd (Walk.not_nil_of_ne (Ne.symm hy'))))
    simp [hbranch]

private theorem path_gate {V : Type} {T : SimpleGraph V} (hT : T.IsTree)
    {s : Set V} (hs : (T.induce s).Connected) (root z : V) (hz : z ∈ s)
    (hmin : ∀ v ∈ s, T.dist root z ≤ T.dist root v) (v : V) (hv : v ∈ s) :
    z ∈ (treePath hT root v).support := by
  classical
  by_cases hzr : root = z
  · subst root
    exact Walk.start_mem_support _
  by_cases hvz : v = z
  · subst v
    exact Walk.end_mem_support _
  let a := (treePath hT z root).snd
  have hadj : T.Adj z a := Walk.adj_snd (Walk.not_nil_of_ne (Ne.symm hzr))
  have hr : branch hT z root = some a := by simp [branch, hzr, a]
  have hdiff : branch hT z v ≠ branch hT z root := by
    intro h
    have hva : branch hT z v = some a := h.trans hr
    have hamem := (branch_eq_some_iff hT hadj).mp hva
    have ha := tree_path_in_connected_induce hT hs hz hv
      (treePath hT z v) (treePath_isPath hT z v) a hamem
    have hdist := dist_step hT hadj root
    rw [ite_eq_left hr, T.dist_comm (u := a) (v := root), T.dist_comm (u := z) (v := root)] at hdist
    have := hmin a ha
    omega
  exact root_mem_path_of_separation hT (Or.inr (Or.inr (Ne.symm hdiff)))

private theorem dist_le_of_on_path {V : Type} [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {root a v : V} {p : T.Walk root v} (hp : p.IsPath) (ha : a ∈ p.support) :
    (p.takeUntil a ha).length = T.dist root a := by
  have heq : p.takeUntil a ha = treePath hT root a :=
    (hT.existsUnique_path root a).unique (hp.takeUntil ha) (treePath_isPath hT root a)
  rw [heq, treePath_length]

private theorem suffix_mem_of_dist_le {V : Type} [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {root a z v : V} {p : T.Walk root v} (hp : p.IsPath)
    (ha : a ∈ p.support) (hz : z ∈ p.support) (hle : T.dist root a ≤ T.dist root z) :
    z ∈ (p.dropUntil a ha).support := by
  classical
  by_cases heq : z = a
  · subst z
    exact Walk.start_mem_support _
  have hor : z ∈ (p.takeUntil a ha).support ∨ z ∈ (p.dropUntil a ha).support := by
    rw [← Walk.mem_support_append_iff, p.take_spec ha]
    exact hz
  refine hor.resolve_left fun hleft => ?_
  have hstrict := Walk.length_takeUntil_lt_length hleft heq
  rw [dist_le_of_on_path hT (hp.takeUntil ha) hleft, dist_le_of_on_path hT hp ha] at hstrict
  omega

/-- Finite Helly property for nonempty connected induced subtrees. -/
private theorem tree_helly {I V : Type} [Fintype I] [Nonempty I] [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (s : I → Set V)
    (hs : ∀ i, (T.induce (s i)).Connected)
    (hpair : ∀ i j, (s i ∩ s j).Nonempty) :
    ∃ v, ∀ i, v ∈ s i := by
  classical
  obtain ⟨root⟩ := hT.connected.nonempty
  have hnear (i : I) : ∃ a ∈ s i, ∀ b ∈ s i, T.dist root a ≤ T.dist root b := by
    obtain ⟨v⟩ := (hs i).nonempty
    let members := Finset.univ.filter (· ∈ s i)
    obtain ⟨a, ha, hmin⟩ := Finset.exists_max_image members
      (fun b => OrderDual.toDual (T.dist root b))
      ⟨v.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.property⟩⟩
    exact ⟨a, (Finset.mem_filter.mp ha).2,
      fun b hb => hmin b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)⟩
  choose gate hgate hmin using hnear
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => T.dist root (gate j)) Finset.univ_nonempty
  refine ⟨gate i, fun j => ?_⟩
  obtain ⟨v, hvi, hvj⟩ := hpair i j
  have ha := path_gate hT (hs j) root (gate j) (hgate j) (hmin j) v hvj
  have hz := path_gate hT (hs i) root (gate i) (hgate i) (hmin i) v hvi
  let p := treePath hT root v
  have hp : p.IsPath := treePath_isPath hT root v
  have hmem := suffix_mem_of_dist_le hT hp ha hz (hi j (Finset.mem_univ _))
  exact tree_path_in_connected_induce hT (hs j) (hgate j) hvj
    (p.dropUntil (gate j) ha) (hp.dropUntil ha) (gate i) hmem

/-- The square rook graph, with row and column labels in \(\mathrm{Fin}\ n\). -/
def squareRookGraph (n : ℕ) : SimpleGraph (Fin n × Fin n) :=
  SimpleGraph.boxProd ⊤ ⊤

/-- A rectangle with at least \`k\` rows and at least \`k\` columns. -/
def hasRookRectangle {n : ℕ} (k : ℕ) (B : Set (Fin n × Fin n)) : Prop :=
  ∃ r c : Finset (Fin n), k ≤ r.card ∧ k ≤ c.card ∧
    ∀ i ∈ r, ∀ j ∈ c, (i,j) ∈ B

private theorem finite_tree_rook_rectangle {n : ℕ} (hn : 0 < n) {W : Type} [Fintype W]
    {T : SimpleGraph W} (hT : T.IsTree) (bag : W → Set (Fin n × Fin n))
    (he : ∀ ⦃u v⦄, (squareRookGraph n).Adj u v → ∃ x, u ∈ bag x ∧ v ∈ bag x)
    (hv : ∀ v, (T.induce {x | v ∈ bag x}).Connected) :
    ∃ x, hasRookRectangle ((n+2)/3) (bag x) := by
  classical
  have := Fin.pos_iff_nonempty.mp hn
  have hclique {f : Fin n → Fin n × Fin n}
      (hf : ∀ i j, i ≠ j → (squareRookGraph n).Adj (f i) (f j)) :
      ∃ x, ∀ i, f i ∈ bag x := by
    apply tree_helly hT (fun i => {x | f i ∈ bag x}) (fun i => hv (f i))
    intro i j
    by_cases hij : i = j
    · subst j
      obtain ⟨x⟩ := (hv (f i)).nonempty
      exact ⟨x.val, x.property, x.property⟩
    · exact he (hf i j hij)
  have hrow (i : Fin n) : ∃ x, ∀ j, (i,j) ∈ bag x :=
    hclique (f := fun j => (i,j)) fun _ _ h =>
      SimpleGraph.boxProd_adj_right.mpr ((SimpleGraph.top_adj _ _).mpr h)
  have hcol (j : Fin n) : ∃ x, ∀ i, (i,j) ∈ bag x :=
    hclique (f := fun i => (i,j)) fun _ _ h =>
      SimpleGraph.boxProd_adj_left.mpr ((SimpleGraph.top_adj _ _).mpr h)
  choose r hr using hrow
  choose c hc using hcol
  obtain ⟨x, hbalanced⟩ := exists_balanced_branches hT r c
  refine ⟨x, rectangle_from_balanced_branches hn (branch hT x ∘ r)
    (branch hT x ∘ c) (bag x) ?_ hbalanced⟩
  intro i j h
  have hp := root_mem_path_of_separation hT h
  exact tree_path_in_connected_induce hT (hv (i,j)) (hr i j) (hc j i)
    (treePath hT (r i) (c j)) (treePath_isPath hT _ _) x hp

/-- The lower bound with the optimal constant in arXiv:2612.04784v1,
Lemma 5.6 and the open question immediately following it. -/
theorem rook_rectangle_one_third {n : ℕ} (hn : 0 < n) {W : Type}
    {T : SimpleGraph W} (hT : T.IsTree) (bag : W → Set (Fin n × Fin n))
    (he : ∀ ⦃u v⦄, (squareRookGraph n).Adj u v → ∃ x, u ∈ bag x ∧ v ∈ bag x)
    (hv : ∀ v, (T.induce {x | v ∈ bag x}).Connected) :
    ∃ x, hasRookRectangle ((n+2)/3) (bag x) := by
  obtain ⟨s, hs, hse, hsv⟩ := exists_finite_restriction bag hT he hv
  obtain ⟨x, hx⟩ := finite_tree_rook_rectangle hn hs (fun x : (s : Set W) => bag x) hse hsv
  exact ⟨x.val, hx⟩

/-- Three classes, each with at most ceil(n/3) labels. -/
private theorem exists_different_class {n : ℕ} (r : Finset (Fin n))
    (hr : (n + 2)/3 < r.card) (d : ℕ) : ∃ i ∈ r, i.val % 3 ≠ d := by
  by_contra! h
  have hbound : r.card ≤ (Finset.range ((n+2)/3)).card := by
    refine Finset.card_le_card_of_injOn (fun i : Fin n => i.val / 3) ?_ ?_
    · intro i _
      have hi := i.isLt
      apply Finset.mem_range.mpr
      change i.val / 3 < (n+2)/3
      omega
    · intro i hi j hj heq
      have hi' := h i hi
      have hj' := h j hj
      apply Fin.ext
      change i.val / 3 = j.val / 3 at heq
      omega
  rw [Finset.card_range] at hbound
  omega

private def rookStarBags (n : ℕ) (x : Fin 4) : Set (Fin n × Fin n) :=
  {z | (x = 3 ∧ z.1.val % 3 ≠ z.2.val % 3) ∨
    x.val = z.1.val % 3 ∨ x.val = z.2.val % 3}

private theorem rookStar_is_decomposition (n : ℕ) :
    isFiniteTreeDecomposition (squareRookGraph n) (starGraph (3 : Fin 4)) (rookStarBags n) := by
  refine ⟨isTree_starGraph _, ?_, ?_⟩
  · intro u v huv
    rcases (SimpleGraph.boxProd_adj.mp huv) with ⟨_, h⟩ | ⟨_, h⟩
    · let x : Fin 4 := ⟨u.2.val % 3, by omega⟩
      refine ⟨x, Or.inr (Or.inr rfl), Or.inr (Or.inr ?_)⟩
      exact congrArg (fun i : Fin n => i.val % 3) h
    · let x : Fin 4 := ⟨u.1.val % 3, by omega⟩
      refine ⟨x, Or.inr (Or.inl rfl), Or.inr (Or.inl ?_)⟩
      exact congrArg (fun i : Fin n => i.val % 3) h
  · rintro ⟨i, j⟩
    by_cases hij : i.val % 3 = j.val % 3
    · let x : Fin 4 := ⟨i.val % 3, by omega⟩
      have heq : {y | (i,j) ∈ rookStarBags n y} = {x} := by
        ext y
        change (y = 3 ∧ i.val % 3 ≠ j.val % 3 ∨
          y.val = i.val % 3 ∨ y.val = j.val % 3) ↔ y ∈ ({x} : Set (Fin 4))
        simp only [hij, ne_eq, not_true_eq_false, and_false, false_or, or_self,
          Set.mem_singleton_iff]
        exact Iff.trans (by change (y.val = j.val % 3) ↔ y.val = i.val % 3; rw [hij])
          Fin.ext_iff.symm
      rw [heq]
      have : Nonempty ({x} : Set (Fin 4)) := ⟨⟨x, rfl⟩⟩
      exact ⟨Preconnected.of_subsingleton⟩
    · let centre : {y | (i,j) ∈ rookStarBags n y} :=
        ⟨3, Or.inl ⟨rfl, hij⟩⟩
      apply Connected.of_isUniversal (v := centre)
      intro v hne
      exact SimpleGraph.starGraph_center_adj (fun h => hne (Subtype.ext h))

private theorem rookStar_has_no_larger_rectangle (n : ℕ) (x : Fin 4) :
    ¬ hasRookRectangle ((n+2)/3 + 1) (rookStarBags n x) := by
  rintro ⟨r, c, hr, hc, hrc⟩
  have hrow : (n+2)/3 < r.card := hr
  have hcol : (n+2)/3 < c.card := hc
  by_cases hx : x = 3
  · subst x
    obtain ⟨i, hi, _⟩ := exists_different_class r hrow 3
    obtain ⟨i', hi', hdiff⟩ := exists_different_class r hrow (i.val % 3)
    obtain ⟨j, hj, _⟩ := exists_different_class c hcol 3
    obtain ⟨j', hj', hdiff'⟩ := exists_different_class c hcol (j.val % 3)
    have hneq (a) (ha : a ∈ r) (b) (hb : b ∈ c) : a.val % 3 ≠ b.val % 3 := by
      rcases hrc a ha b hb with ⟨_, h⟩ | h | h
      · exact h
      · change 3 = a.val % 3 at h
        omega
      · change 3 = b.val % 3 at h
        omega
    have h₁ := hneq i hi j hj
    have h₂ := hneq i hi j' hj'
    have h₃ := hneq i' hi' j hj
    have h₄ := hneq i' hi' j' hj'
    omega
  · obtain ⟨i, hi, hxi⟩ := exists_different_class r hrow x.val
    obtain ⟨j, hj, hxj⟩ := exists_different_class c hcol x.val
    rcases hrc i hi j hj with ⟨h, _⟩ | h | h
    · exact hx h
    · exact hxi h.symm
    · exact hxj h.symm

/-- For every n, the three-leaf star of Illingworth et al. witnesses sharpness. -/
theorem rook_rectangle_sharp (n : ℕ) :
    ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (bag : Fin m → Set (Fin n × Fin n)),
      isFiniteTreeDecomposition (squareRookGraph n) T bag ∧
      ∀ x, ¬ hasRookRectangle ((n+2)/3 + 1) (bag x) :=
  ⟨4, starGraph 3, rookStarBags n, rookStar_is_decomposition n,
    rookStar_has_no_larger_rectangle n⟩

/-- Exact universal rectangle size in tree-decompositions of square rook graphs.
For every positive board order, the guaranteed side is ceil(n/3), and
there is a finite star decomposition that admits no larger guarantee. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 0 < n →
    (∀ (W : Type) (T : SimpleGraph W) (bag : W → Set (Fin n × Fin n)),
      T.IsTree →
      (∀ ⦃u v⦄, (squareRookGraph n).Adj u v → ∃ x, u ∈ bag x ∧ v ∈ bag x) →
      (∀ v, (T.induce {x | v ∈ bag x}).Connected) →
      ∃ x, hasRookRectangle ((n + 2) / 3) (bag x)) ∧
    (∃ (m : ℕ) (T : SimpleGraph (Fin m)) (bag : Fin m → Set (Fin n × Fin n)),
      isFiniteTreeDecomposition (squareRookGraph n) T bag ∧
      ∀ x, ¬ hasRookRectangle ((n + 2) / 3 + 1) (bag x))

theorem wishpool_target_verified : wishpool_target_prop := by
  intro n hn
  exact ⟨fun _ _ bag hT he hv => rook_rectangle_one_third hn hT bag he hv,
    rook_rectangle_sharp n⟩
