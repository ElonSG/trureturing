import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Tactic.Ring

open SimpleGraph
open scoped BigOperators

/-- A finite labelling of layers. Edges meet the same or consecutive layers. -/
def IsGraphLayering {V : Type} (G : SimpleGraph V) {m : ℕ} (label : V → Fin m) : Prop :=
  ∀ ⦃u v⦄, G.Adj u v → (label u).val ≤ (label v).val + 1 ∧
    (label v).val ≤ (label u).val + 1

/-- The window consisting of the indexed layer and the following layer.
The final index may have no following layer. -/
def twoLayerWindow {V : Type} {m : ℕ} (label : V → Fin m) (i : Fin m) : Set V :=
  {v | (label v).val = i.val ∨ (label v).val = i.val + 1}

/-- The unstarred two-layer parameter is at most d. A finite certificate
uses the complete-graph base case, the maximum over connected components,
or one step of vertex deletion or window decomposition. -/
inductive LayTwoLE : {V : Type} → SimpleGraph V → ℕ → Prop
  | complete {V : Type} {G : SimpleGraph V} {d : ℕ}
      (hc : G = ⊤) (hcard : Nat.card V ≤ d) : LayTwoLE G d
  | components {V : Type} {G : SimpleGraph V} {d : ℕ} (hdisc : ¬ G.Connected)
      (hsub : ∀ C : G.ConnectedComponent, LayTwoLE C.toSimpleGraph d) : LayTwoLE G d
  | delete {V : Type} {G : SimpleGraph V} {d : ℕ} (hc : G.Connected) (hn : G ≠ ⊤)
      (v : V) (hsub : LayTwoLE (G.induce ({v}ᶜ : Set V)) d) : LayTwoLE G (d + 1)
  | windows {V : Type} {G : SimpleGraph V} {d m : ℕ} (hc : G.Connected) (hn : G ≠ ⊤)
      (label : V → Fin m) (hlayer : IsGraphLayering G label)
      (hproper : ∀ i, twoLayerWindow label i ≠ Set.univ)
      (hsub : ∀ i, LayTwoLE (G.induce (twoLayerWindow label i)) d) : LayTwoLE G (d + 1)

private theorem layer_window_covers_edge {V : Type} {G : SimpleGraph V} {m : ℕ}
    {label : V → Fin m} (hlayer : IsGraphLayering G label) {u v : V} (h : G.Adj u v) :
    ∃ i, u ∈ twoLayerWindow label i ∧ v ∈ twoLayerWindow label i := by
  obtain ⟨hu, hv⟩ := hlayer h
  by_cases hle : (label u).val ≤ (label v).val
  · refine ⟨label u, Or.inl rfl, ?_⟩
    change (label v).val = (label u).val ∨ (label v).val = (label u).val + 1
    omega
  · refine ⟨label v, ?_, Or.inl rfl⟩
    change (label u).val = (label v).val ∨ (label u).val = (label v).val + 1
    omega

private theorem layTwoLE_isEmpty_of_zero {V : Type} {G : SimpleGraph V} {d : ℕ}
    (h : LayTwoLE G d) : ∀ [Finite V], d = 0 → IsEmpty V := by
  induction h with
  | complete _ hcard =>
    intro _ hd
    exact (Nat.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hd ▸ hcard))).resolve_right
      (Finite.not_infinite inferInstance)
  | @components V G d _ _ ih =>
    intro _ hd
    exact ⟨fun v => (ih (G.connectedComponentMk v) hd).false ⟨v, rfl⟩⟩
  | delete => omega
  | windows => omega

private theorem layTwoLE_edgeless_of_le_one {V : Type} {G : SimpleGraph V} {d : ℕ}
    (h : LayTwoLE G d) : ∀ [Finite V], d ≤ 1 → G = ⊥ := by
  induction h with
  | complete h hc =>
    intro _ hd
    have hsub := Finite.card_le_one_iff_subsingleton.mp (hc.trans hd)
    ext u v
    simp only [bot_adj, iff_false]
    exact fun huv => huv.ne (hsub.elim u v)
  | @components V G d _ _ ih =>
    intro _ hd
    ext u v
    simp only [bot_adj, iff_false]
    intro huv
    let C := G.connectedComponentMk u
    have hu : u ∈ C.supp := rfl
    have hv : v ∈ C.supp :=
      (ConnectedComponent.mem_supp_iff C v).mpr (ConnectedComponent.connectedComponentMk_eq_of_adj huv).symm
    have ha : C.toSimpleGraph.Adj ⟨u, hu⟩ ⟨v, hv⟩ := huv
    rw [ih C hd] at ha
    exact ha
  | @delete V G d _ _ r hs _ =>
    intro _ hd
    have hz := layTwoLE_isEmpty_of_zero hs (by omega)
    have hforall (v : V) : v = r := by
      by_contra hv
      exact hz.false ⟨v, hv⟩
    ext u v
    simp only [bot_adj, iff_false]
    intro huv
    exact huv.ne ((hforall u).trans (hforall v).symm)
  | @windows V G d m _ _ label hlayer _ hs _ =>
    intro _ hd
    ext u v
    simp only [bot_adj, iff_false]
    intro huv
    obtain ⟨i, hi, _⟩ := layer_window_covers_edge hlayer huv
    exact (layTwoLE_isEmpty_of_zero (hs i) (by omega)).false ⟨u, hi⟩

/-- Count two orientations of each edge, avoiding any computational
decidability assumptions about the graph. -/
private noncomputable def orientedCount {V : Type} (G : SimpleGraph V) : ℕ :=
  Nat.card G.Dart

private theorem orientedCount_eq {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : orientedCount G = 2 * G.edgeFinset.card := by
  rw [orientedCount, Nat.card_eq_fintype_card, G.dart_card_eq_twice_card_edges]

private theorem orientedCount_of_empty {V : Type} (G : SimpleGraph V) (h : G = ⊥) :
    orientedCount G = 0 := by
  subst G
  exact Nat.card_eq_zero.mpr (Or.inl ⟨fun d => d.adj⟩)

private theorem orientedCount_of_cover {V I : Type} [Finite V] [Finite I]
    (G : SimpleGraph V) (bags : I → Set V) (M : ℕ)
    (he : ∀ ⦃u v⦄, G.Adj u v → ∃ i, u ∈ bags i ∧ v ∈ bags i)
    (hcard : Nat.card (Σ i, bags i) ≤ M)
    (K : ℕ) (hbound : ∀ i, orientedCount (G.induce (bags i)) ≤ K * Nat.card (bags i)) :
    orientedCount G ≤ K * M := by
  classical
  let := Fintype.ofFinite V
  let := Fintype.ofFinite I
  let (i : I) : Fintype (bags i) := Fintype.ofFinite _
  let (i : I) : Fintype (G.induce (bags i)).Dart := Fintype.ofFinite _
  have hchoose (d : G.Dart) : ∃ i, d.fst ∈ bags i ∧ d.snd ∈ bags i := he d.adj
  choose tag htag using hchoose
  let liftDart (d : G.Dart) : Σ i, (G.induce (bags i)).Dart :=
    ⟨tag d, ⟨(⟨d.fst, (htag d).1⟩, ⟨d.snd, (htag d).2⟩), d.adj⟩⟩
  let forget (p : Σ i, (G.induce (bags i)).Dart) : V × V :=
    (p.2.fst.val, p.2.snd.val)
  have hinj : Function.Injective liftDart := fun a b h =>
    SimpleGraph.Dart.ext a b (congrArg forget h)
  calc
    orientedCount G ≤ Nat.card (Σ i, (G.induce (bags i)).Dart) :=
      Nat.card_le_card_of_injective liftDart hinj
    _ = ∑ i, orientedCount (G.induce (bags i)) := by
      simp only [orientedCount, Nat.card_eq_fintype_card, Fintype.card_sigma]
    _ ≤ ∑ i, K * Nat.card (bags i) := Finset.sum_le_sum (fun i _ => hbound i)
    _ = K * Nat.card (Σ i, bags i) := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_sigma, Finset.mul_sum]
    _ ≤ K * M := Nat.mul_le_mul_left _ hcard

private theorem component_cover_card {V : Type} [Finite V] (G : SimpleGraph V) :
    Nat.card (Σ C : G.ConnectedComponent, C.supp) ≤ Nat.card V := by
  apply Nat.card_le_card_of_injective (fun p => p.2.val)
  rintro ⟨C, u, hu⟩ ⟨D, v, hv⟩ h
  change u = v at h
  subst v
  have heq : C = D :=
    ((C.mem_supp_iff u).mp hu).symm.trans ((D.mem_supp_iff u).mp hv)
  exact Sigma.ext heq (by cases heq; rfl)

private theorem window_cover_card {V : Type} [Finite V] {m : ℕ} (label : V → Fin m) :
    Nat.card (Σ i, twoLayerWindow label i) ≤ 2 * Nat.card V := by
  classical
  let f (p : Σ i, twoLayerWindow label i) : Bool × V :=
    (decide ((label p.2.val).val = p.1.val), p.2.val)
  have hinj : Function.Injective f := by
    rintro ⟨i, u, hu⟩ ⟨j, v, hv⟩ h
    have heq := congrArg Prod.snd h
    change u = v at heq
    subst v
    have hbool := congrArg Prod.fst h
    simp only [f, decide_eq_decide] at hbool
    change (label u).val = i.val ∨ (label u).val = i.val + 1 at hu
    change (label u).val = j.val ∨ (label u).val = j.val + 1 at hv
    have := Fin.ext (show i.val = j.val by omega)
    subst j
    rfl
  simpa [Nat.card_prod] using Nat.card_le_card_of_injective f hinj

private theorem deleted_vertex_count_le {V : Type} [Finite V] (v : V) :
    Nat.card ({v}ᶜ : Set V) ≤ Nat.card V :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

private theorem orientedCount_le_deleted_plus {V : Type} [Finite V]
    (G : SimpleGraph V) (v : V) :
    orientedCount G ≤ orientedCount (G.induce ({v}ᶜ : Set V)) + 2 * Nat.card V := by
  classical
  let := Fintype.ofFinite V
  rw [orientedCount_eq, orientedCount_eq, G.card_edgeFinset_induce_compl_singleton,
    G.card_edgeFinset_deleteIncidenceSet, Nat.card_eq_fintype_card]
  have hdeg : G.degree v ≤ Fintype.card V := by
    rw [← G.card_neighborFinset_eq_degree, ← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ _)
  omega

private theorem twice_pow_bound (d : ℕ) : d ≤ 2 * 2^(d-2) := by
  induction d with
  | zero => simp
  | succ d ih =>
    by_cases hd : d < 2
    · have hp : 0 < 2^(d+1-2) := by exact pow_pos (by decide) _
      omega
    · have hp : 0 < 2^(d-2) := by exact pow_pos (by decide) _
      rw [show d+1-2 = (d-2)+1 by omega, pow_succ]
      omega

/-- Every finite unstarred two-layer certificate of budget d bounds
the number of oriented edges by twice 2^(d-2) times the order. -/
private theorem oriented_density_upper {V : Type} {G : SimpleGraph V} {d : ℕ}
    (h : LayTwoLE G d) :
    ∀ [Finite V], orientedCount G ≤ (2 * 2^(d-2)) * Nat.card V := by
  induction h with
  | @complete V G d _ hcard =>
    intro _
    have hinj : Function.Injective (SimpleGraph.Dart.toProd : G.Dart → V × V) :=
      SimpleGraph.Dart.toProd_injective
    have hc := Nat.card_le_card_of_injective _ hinj
    rw [Nat.card_prod] at hc
    exact hc.trans (Nat.mul_le_mul_right _ (hcard.trans (twice_pow_bound d)))
  | @components V G d _ _ ih =>
    intro _
    exact orientedCount_of_cover G (fun C : G.ConnectedComponent => C.supp)
      (Nat.card V) (fun _ _ h =>
        ⟨G.connectedComponentMk _, rfl, (ConnectedComponent.mem_supp_iff ..).mpr
          (ConnectedComponent.connectedComponentMk_eq_of_adj h).symm⟩)
      (component_cover_card G) _ (fun i => ih i)
  | @delete V G d _ _ v hd ih =>
    intro _
    have hstep := orientedCount_le_deleted_plus G v
    by_cases hd' : d ≤ 1
    · have he := orientedCount_of_empty _ (layTwoLE_edgeless_of_le_one hd hd')
      rw [he, zero_add] at hstep
      have hpow : 1 ≤ 2^(d+1-2) := pow_pos (show 0 < (2 : ℕ) by decide) _
      exact hstep.trans (Nat.mul_le_mul_right _ (by omega))
    · have hpow : 1 ≤ 2^(d-2) := pow_pos (show 0 < (2 : ℕ) by decide) _
      have ih' := ih.trans (Nat.mul_le_mul_left _ (deleted_vertex_count_le v))
      have hmul : 2 * 2^(d-2) + 2 ≤ 2 * 2^(d+1-2) := by
        rw [show d+1-2 = (d-2)+1 by omega, pow_succ]
        omega
      exact hstep.trans ((Nat.add_le_add_right ih' _).trans (by
        rw [← Nat.add_mul]
        exact Nat.mul_le_mul_right _ hmul))
  | @windows V G d m _ _ l hl _ hs ih =>
    intro _
    by_cases hd : d ≤ 1
    · have he := orientedCount_of_cover G (twoLayerWindow l) (2 * Nat.card V)
        (fun _ _ h => layer_window_covers_edge hl h) (window_cover_card l) 0
        (fun i => by rw [orientedCount_of_empty _ (layTwoLE_edgeless_of_le_one (hs i) hd), zero_mul])
      exact he.trans (by simp)
    · have he := orientedCount_of_cover G (twoLayerWindow l) (2 * Nat.card V)
        (fun _ _ h => layer_window_covers_edge hl h) (window_cover_card l) _ (fun i => ih i)
      calc
        _ ≤ (2 * 2^(d-2)) * (2 * Nat.card V) := he
        _ = (2 * 2^(d+1-2)) * Nat.card V := by
          rw [show d+1-2 = (d-2)+1 by omega, pow_succ]
          ring

/-- The improved universal edge bound in the fixed edition's units. -/
theorem layTwo_density_upper {V : Type} [Finite V] {G : SimpleGraph V} {d : ℕ}
    (h : LayTwoLE G d) : Nat.card G.edgeSet ≤ 2^(d-2) * Nat.card V := by
  classical
  let := Fintype.ofFinite V
  have hu : Fintype.card G.edgeSet = G.edgeFinset.card := by simp [edgeFinset]
  have h' := oriented_density_upper h
  rw [orientedCount_eq] at h'
  rw [Nat.card_eq_fintype_card, hu]
  rw [Nat.mul_assoc] at h'
  omega

private theorem layTwoLE_mono {V : Type} {G : SimpleGraph V} {d : ℕ}
    (h : LayTwoLE G d) : ∀ e, d ≤ e → LayTwoLE G e := by
  induction h with
  | complete hc hcard => exact fun e he => .complete hc (hcard.trans he)
  | components hdisc _ ih => exact fun e he => .components hdisc (fun C => ih C e he)
  | @delete V G d hc hn v _ ih =>
    intro e he
    cases e with
    | zero => omega
    | succ e => exact .delete hc hn v (ih e (by omega))
  | @windows V G d m hc hn label hlayer hp _ ih =>
    intro e he
    cases e with
    | zero => omega
    | succ e => exact .windows hc hn label hlayer hp (fun i => ih i e (by omega))

private theorem layTwoLE_edgeless {V : Type} [Finite V] {G : SimpleGraph V}
    (h : G = ⊥) : LayTwoLE G 1 := by
  by_cases hc : G.Connected
  · have hsub (u v : V) : u = v := by
      have h' := hc u v
      simpa [h] using h'
    let : Subsingleton V := ⟨hsub⟩
    apply LayTwoLE.complete
    · ext u v
      simp [h, Subsingleton.elim u v]
    · exact Finite.card_le_one_iff_subsingleton.mpr inferInstance
  · apply LayTwoLE.components hc
    intro C
    have hsub (u v : C) : u = v := by
      apply Subtype.ext
      have hu : G.connectedComponentMk u.val = C := u.property
      have hv : G.connectedComponentMk v.val = C := v.property
      have hh := ConnectedComponent.exact (hu.trans hv.symm)
      simpa [h] using hh
    let : Subsingleton C := ⟨hsub⟩
    refine .complete ?_ ?_
    · ext u v
      exact iff_of_false (fun ha => ha.ne (hsub u v)) (by simp [hsub u v])
    · exact Finite.card_le_one_iff_subsingleton.mpr inferInstance

private theorem card_of_cut_complete {V : Type} [Finite V] {G : SimpleGraph V}
    (hc : G = ⊤) (side : V → Bool)
    (hedge : ∀ ⦃u v⦄, G.Adj u v → side u ≠ side v) :
    Nat.card V ≤ 2 := by
  apply (Nat.card_le_card_of_injective side ?_).trans (by simp)
  intro u v huv
  by_contra hn
  exact hedge (hc.symm ▸ (SimpleGraph.top_adj _ _).mpr hn) huv

private theorem restricted_cut_card {V : Type} [Finite V]
    (s : Set V) (side : V → Bool) :
    Nat.card {v : s // side v.val = true} ≤ Nat.card {v : V // side v = true} :=
  Nat.card_le_card_of_injective (fun v => ⟨v.val.val, v.property⟩)
    (fun _ _ h => Subtype.ext (Subtype.ext
      (congrArg (fun x : {v : V // side v = true} => x.val) h)))

private theorem layTwoLE_of_cut_bound (k : ℕ) {V : Type} [Finite V]
    {G : SimpleGraph V} (side : V → Bool)
    (hedge : ∀ ⦃u v⦄, G.Adj u v → side u ≠ side v)
    (hs : Nat.card {v : V // side v = true} ≤ 2^k) : LayTwoLE G (k+2) := by
  induction k generalizing V with
  | zero =>
    have build {W : Type} [Finite W] {H : SimpleGraph W} (side : W → Bool)
        (hedge : ∀ ⦃u v⦄, H.Adj u v → side u ≠ side v)
        (hs : Nat.card {v : W // side v = true} ≤ 1)
        (hc : H.Connected) : LayTwoLE H 2 := by
      by_cases hcomp : H = ⊤
      · exact .complete hcomp (card_of_cut_complete hcomp side (fun _ _ h => hedge h))
      by_cases hex : ∃ v, side v = true
      · obtain ⟨r, hr⟩ := hex
        have hsub := Finite.card_le_one_iff_subsingleton.mp hs
        refine .delete hc hcomp r (layTwoLE_edgeless ?_)
        ext u v
        simp only [bot_adj, iff_false]
        intro huv
        have hne := hedge (show H.Adj u.val v.val from huv)
        have heq (x : ↑({r}ᶜ : Set W)) : side x.val = false := by
          cases h : side x.val with
          | false => rfl
          | true =>
            exact (x.property (congrArg Subtype.val (hsub.elim ⟨x.val, h⟩ ⟨r, hr⟩))).elim
        exact hne ((heq u).trans (heq v).symm)
      · refine layTwoLE_mono (layTwoLE_edgeless ?_) 2 (by decide)
        ext u v
        simp only [bot_adj, iff_false]
        intro huv
        have heq (x : W) : side x = false := by
          cases h : side x with
          | false => rfl
          | true => exact (hex ⟨x, h⟩).elim
        exact hedge huv ((heq u).trans (heq v).symm)
    by_cases hconn : G.Connected
    · exact build side (fun _ _ h => hedge h) (by simpa using hs) hconn
    · refine .components hconn fun C =>
        build (fun v => side v.val) (fun _ _ h => hedge h) ?_ C.connected_toSimpleGraph
      exact (restricted_cut_card C.supp side).trans (by simpa using hs)
  | succ k ih =>
    classical
    have build {W : Type} [Finite W] {H : SimpleGraph W} (side : W → Bool)
        (hedge : ∀ ⦃u v⦄, H.Adj u v → side u ≠ side v)
        (hs : Nat.card {v : W // side v = true} ≤ 2^(k+1))
        (hc : H.Connected) : LayTwoLE H (k+1+2) := by
      by_cases hcomp : H = ⊤
      · exact .complete hcomp ((card_of_cut_complete hcomp side (fun _ _ h => hedge h)).trans (by omega))
      by_cases hsmall : Nat.card {v : W // side v = true} ≤ 2^k
      · exact layTwoLE_mono (ih side (fun _ _ h => hedge h) hsmall) _ (by omega)
      let := Fintype.ofFinite W
      let left := Finset.univ.filter (fun v : W => side v = true)
      have hleft : Nat.card {v : W // side v = true} = left.card := by
        simp [left, Nat.card_eq_fintype_card, Fintype.card_subtype]
      obtain ⟨A, hA, hAc⟩ := Finset.exists_subset_card_eq (n := 2^k)
        (hleft ▸ Nat.le_of_lt (Nat.lt_of_not_ge hsmall))
      let B := left \ A
      have hBc : B.card ≤ 2^k := by
        have hsum := Finset.card_sdiff_add_card_eq_card hA
        change B.card + A.card = left.card at hsum
        rw [hleft, pow_succ] at hs
        omega
      let label (v : W) : Fin 3 :=
        if v ∈ A then 0 else if side v then 2 else 1
      have hlayer : IsGraphLayering H label := by
        intro u v huv
        have hne := hedge huv
        have hAleft (w : W) (hw : w ∈ A) : side w = true :=
          (Finset.mem_filter.mp (hA hw)).2
        by_cases hu : u ∈ A <;> by_cases hv : v ∈ A <;>
          cases hsu : side u <;> cases hsv : side v <;>
          simp_all [label]
      have hAnonempty : A.Nonempty := by
        apply Finset.card_pos.mp
        rw [hAc]
        exact pow_pos (by decide) _
      have hBnonempty : B.Nonempty := by
        apply Finset.card_pos.mp
        have hsum := Finset.card_sdiff_add_card_eq_card hA
        change B.card + A.card = left.card at hsum
        omega
      have hzero (v : W) (h : v ∈ A) : label v = 0 := by simp [label, h]
      have htwo (v : W) (h : v ∈ B) : label v = 2 := by
        have h' := Finset.mem_sdiff.mp h
        simp [label, h'.2, (Finset.mem_filter.mp h'.1).2]
      have hproper (i : Fin 3) : twoLayerWindow label i ≠ Set.univ := by
        intro h
        obtain ⟨a, ha⟩ := hAnonempty
        obtain ⟨b, hb⟩ := hBnonempty
        have ha' : a ∈ twoLayerWindow label i := h ▸ Set.mem_univ a
        have hb' : b ∈ twoLayerWindow label i := h ▸ Set.mem_univ b
        change (label a).val = i.val ∨ (label a).val = i.val + 1 at ha'
        change (label b).val = i.val ∨ (label b).val = i.val + 1 at hb'
        rw [hzero a ha] at ha'
        rw [htwo b hb] at hb'
        omega
      have hlocal (i : Fin 3) :
          Nat.card {v : twoLayerWindow label i // side v.val = true} ≤ 2^k := by
        let use := if i = 0 then A else B
        have hi (v : {v : twoLayerWindow label i // side v.val = true}) :
            v.val.val ∈ use := by
          have hw := v.val.property
          have hv := v.property
          change (label v.val.val).val = i.val ∨ (label v.val.val).val = i.val + 1 at hw
          by_cases h0 : i = 0
          · subst i
            by_cases ha : v.val.val ∈ A
            · simp [use, ha]
            · simp [label, ha, hv] at hw
          · by_cases ha : v.val.val ∈ A
            · have hlt : 0 < i.val := Nat.pos_of_ne_zero (fun h => h0 (Fin.ext h))
              rw [hzero _ ha] at hw
              omega
            · simp [use, h0, B, left, hv, ha]
        have hcard := Nat.card_le_card_of_injective
          (fun v : {v : twoLayerWindow label i // side v.val = true} => (⟨v.val.val, hi v⟩ : use))
          (fun _ _ h => Subtype.ext (Subtype.ext
            (congrArg (fun x : use => x.val) h)))
        have hcard' : Nat.card {v : twoLayerWindow label i // side v.val = true} ≤ use.card := by
          simpa [Nat.card_eq_fintype_card] using hcard
        exact hcard'.trans (by by_cases h : i = 0 <;> simp [use, h, hAc, hBc])
      exact .windows hc hcomp label hlayer hproper
        (fun i => ih (fun v => side v.val) (fun _ _ h => hedge h) (hlocal i))
    by_cases hconn : G.Connected
    · exact build side (fun _ _ h => hedge h) hs hconn
    · refine .components hconn fun C =>
        build (fun v => side v.val) (fun _ _ h => hedge h) ?_ C.connected_toSimpleGraph
      exact (restricted_cut_card C.supp side).trans hs

private def bipartiteLeft {A B : Type} (v : A ⊕ B) : Bool :=
  match v with
  | .inl _ => true
  | .inr _ => false

private def bipartiteLeftEquiv (A B : Type) :
    {v : A ⊕ B // bipartiteLeft v = true} ≃ A where
  toFun v := match v with
    | ⟨.inl a, _⟩ => a
  invFun a := ⟨.inl a, rfl⟩
  left_inv v := by rcases v with ⟨a | b, h⟩ <;> first | rfl | contradiction
  right_inv a := rfl

/-- The family attaining the limiting upper bound. -/
theorem completeBipartite_layTwoLE (k b : ℕ) :
    LayTwoLE (completeBipartiteGraph (Fin (2^k)) (Fin b)) (k+2) := by
  apply layTwoLE_of_cut_bound k bipartiteLeft
  · rintro (a | b') (c | d) h <;> simp_all [bipartiteLeft, completeBipartiteGraph_adj]
  · rw [Nat.card_congr (bipartiteLeftEquiv _ _)]
    simp

private theorem completeBipartite_edge_count (a b : ℕ) :
    Nat.card (completeBipartiteGraph (Fin a) (Fin b)).edgeSet = a*b := by
  have h := congrArg ENat.toNat
    (encard_edgeSet_completeBipartiteGraph (W₁ := Fin a) (W₂ := Fin b))
  simpa [Set.ncard, ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card] using h

/-- Rational values below the upper bound are exceeded by a finite
complete bipartite graph within the same layer depth. -/
theorem layTwo_density_sharp (d p q : ℕ) (hd : 2 ≤ d) (h : p < q * 2^(d-2)) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      LayTwoLE G d ∧ p * Nat.card V < q * Nat.card G.edgeSet := by
  let k := d-2
  let a := 2^k
  let b := p*a+1
  refine ⟨Fin a ⊕ Fin b, inferInstance, completeBipartiteGraph _ _, ?_, ?_⟩
  · have hh := completeBipartite_layTwoLE k b
    have heq : k+2 = d := by dsimp [k]; omega
    exact heq ▸ hh
  · rw [completeBipartite_edge_count, Nat.card_eq_fintype_card, Fintype.card_sum]
    simp only [Fintype.card_fin]
    have hp : p+1 ≤ q*a := by exact h
    have hprod := Nat.mul_le_mul_right b hp
    calc
      p*(a+b) < (p+1)*b := by
        rw [Nat.mul_add, Nat.add_mul, one_mul]
        dsimp [b]
        omega
      _ ≤ (q*a)*b := hprod
      _ = q*(a*b) := Nat.mul_assoc ..

/-- The same windows on a natural-number indexed layering, as in §1.2. -/
def twoLayerNatWindow {V : Type} (label : V → ℕ) (i : ℕ) : Set V :=
  {v | label v = i ∨ label v = i + 1}

/-- The source recurrence written with all natural-number window indices. -/
inductive LayTwoLENat : {V : Type} → SimpleGraph V → ℕ → Prop
  | complete {V : Type} {G : SimpleGraph V} {d : ℕ}
      (hc : G = ⊤) (hcard : Nat.card V ≤ d) : LayTwoLENat G d
  | components {V : Type} {G : SimpleGraph V} {d : ℕ} (hdisc : ¬ G.Connected)
      (hsub : ∀ C : G.ConnectedComponent, LayTwoLENat C.toSimpleGraph d) : LayTwoLENat G d
  | delete {V : Type} {G : SimpleGraph V} {d : ℕ}
      (hc : G.Connected) (hn : G ≠ ⊤) (v : V)
      (hsub : LayTwoLENat (G.induce ({v}ᶜ : Set V)) d) : LayTwoLENat G (d + 1)
  | windows {V : Type} {G : SimpleGraph V} {d : ℕ}
      (hc : G.Connected) (hn : G ≠ ⊤) (label : V → ℕ)
      (hlayer : ∀ ⦃u v⦄, G.Adj u v → label u ≤ label v + 1 ∧ label v ≤ label u + 1)
      (hproper : ∀ i, twoLayerNatWindow label i ≠ Set.univ)
      (hsub : ∀ i, LayTwoLENat (G.induce (twoLayerNatWindow label i)) d) :
      LayTwoLENat G (d + 1)

private theorem layTwoLENat_of_bounded {V : Type} {G : SimpleGraph V} {d : ℕ}
    (h : LayTwoLE G d) : LayTwoLENat G d := by
  induction h with
  | complete hc hcard => exact .complete hc hcard
  | components hd _ ih => exact .components hd ih
  | delete hc hn v _ ih => exact .delete hc hn v ih
  | @windows V G d m hc hn l hl hp _ ih =>
    let labels (v : V) := (l v).val
    have hempty (i : ℕ) (hi : ¬i < m) : IsEmpty (twoLayerNatWindow labels i) := by
      refine ⟨fun ⟨v, hv⟩ => ?_⟩
      change (l v).val = i ∨ (l v).val = i+1 at hv
      have hv' := (l v).isLt
      omega
    refine .windows hc hn labels hl ?_ ?_
    · intro i heq
      by_cases hi : i < m
      · exact hp ⟨i, hi⟩ heq
      · obtain ⟨v⟩ := hc.nonempty
        exact (hempty i hi).false ⟨v, heq ▸ Set.mem_univ v⟩
    · intro i
      by_cases hi : i < m
      · exact ih ⟨i, hi⟩
      · let hI := hempty i hi
        apply LayTwoLENat.complete
        · ext a
          exact (hI.false a).elim
        · exact (Nat.card_eq_zero.mpr (Or.inl hI)).le.trans (Nat.zero_le _)

private theorem layTwoLE_of_natural {V : Type} {G : SimpleGraph V} {d : ℕ}
    (h : LayTwoLENat G d) : ∀ [Finite V], LayTwoLE G d := by
  induction h with
  | complete hc hcard => intro _; exact .complete hc hcard
  | components hd _ ih => intro _; exact .components hd fun C => ih C
  | delete hc hn v _ ih => intro _; exact .delete hc hn v ih
  | @windows V G d hc hn l hl hp _ ih =>
    intro _
    classical
    let := Fintype.ofFinite V
    let m := (∑ v, l v) + 1
    have hm (v : V) : l v < m := by
      have hlo := Finset.single_le_sum (f := l) (s := Finset.univ)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
      omega
    let l' (v : V) : Fin m := ⟨l v, hm v⟩
    exact .windows hc hn l' hl (fun i => hp i.val) (fun i => ih i.val)

/-- Finite labels omit only empty trailing windows. -/
theorem layTwoLE_iff_natural_windows {V : Type} [Finite V]
    (G : SimpleGraph V) (d : ℕ) : LayTwoLE G d ↔ LayTwoLENat G d :=
  ⟨layTwoLENat_of_bounded, fun h => layTwoLE_of_natural h⟩

/-- Exact upper envelope in the natural-index model. The second conjunct
says that every strictly smaller nonnegative rational density is exceeded
by a finite witness. -/
def wishpool_target_prop : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    (∀ (V : Type) [Finite V] (G : SimpleGraph V),
      LayTwoLENat G d → Nat.card G.edgeSet ≤ 2^(d-2) * Nat.card V) ∧
    (∀ p q : ℕ, p < q * 2^(d-2) →
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
        LayTwoLENat G d ∧ p * Nat.card V < q * Nat.card G.edgeSet)

theorem wishpool_target_verified : wishpool_target_prop := by
  intro d hd
  constructor
  · exact fun _ _ G h => layTwo_density_upper ((layTwoLE_iff_natural_windows G d).mpr h)
  · intro p q h
    obtain ⟨V, hV, G, hG, hdens⟩ := layTwo_density_sharp d p q hd h
    exact ⟨V, hV, G, (layTwoLE_iff_natural_windows G d).mp hG, hdens⟩
