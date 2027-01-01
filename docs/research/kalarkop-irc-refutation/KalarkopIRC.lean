import Mathlib

/-!
Kalarkop–Kaemawichanurat, arXiv:2311.06161v2, Conjecture 1.
The 13-vertex construction and closed-neighborhood argument are credited to the
GPT Pro contribution recorded in trureturing issue 46003.
-/

namespace KalarkopIRC

open SimpleGraph

def ClosedNeighbor {V : Type*} (G : SimpleGraph V) (v w : V) : Prop :=
  w = v ∨ G.Adj v w

def Irredundant {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ v ∈ S, ∃ w, ClosedNeighbor G v w ∧
    ∀ u ∈ S, u ≠ v → ¬ ClosedNeighbor G u w

def Rainbow {V : Type*} {k : ℕ} (color : V → Fin k) (S : Set V) : Prop :=
  ∀ i : Fin k, ∃! v, v ∈ S ∧ color v = i

def IRC {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (color : G.Coloring (Fin k)) : Prop :=
  Function.Surjective color ∧
    ∀ S : Set V, Rainbow color S → Irredundant G S

/-- Literal Conjecture 1, with a proper coloring using its actual number of colors. -/
def claim : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    (∃ k : ℕ, ∃ color : G.Coloring (Fin k), IRC color) →
      ∃ n : ℕ, G.chromaticNumber = n ∧ ∃ color : G.Coloring (Fin n), IRC color

private theorem rainbow_inj {V : Type*} {k : ℕ} {color : V → Fin k} {S : Set V}
    (h : Rainbow color S) : Set.InjOn color S := by
  intro x hx y hy heq
  exact (h (color x)).unique ⟨hx, rfl⟩ ⟨hy, heq.symm⟩

private theorem rainbow_extend {V : Type*} {k : ℕ} {color : V → Fin k}
    (hs : Function.Surjective color) {S : Set V} (hi : Set.InjOn color S) :
    ∃ R : Set V, S ⊆ R ∧ Rainbow color R := by
  classical
  have hex (i : Fin k) : ∃ v, color v = i ∧ ∀ w ∈ S, color w = i → w = v := by
    by_cases h : ∃ w ∈ S, color w = i
    · obtain ⟨v, hvS, hv⟩ := h
      exact ⟨v, hv, fun w hwS hw => hi hwS hvS (hw.trans hv.symm)⟩
    · obtain ⟨v, hv⟩ := hs i
      exact ⟨v, hv, fun w hwS hw => (h ⟨w, hwS, hw⟩).elim⟩
  choose rep hr hs' using hex
  refine ⟨Set.range rep, ?_, ?_⟩
  · intro v hv
    exact ⟨color v, (hs' (color v) v hv rfl).symm⟩
  · intro i
    refine ⟨rep i, ⟨⟨i, rfl⟩, hr i⟩, ?_⟩
    rintro _ ⟨⟨j, rfl⟩, hji⟩
    exact congrArg rep ((hr j).symm.trans hji)

abbrev Vertex := Fin 13
abbrev Part := Fin 4

def part (v : Vertex) : Part :=
  if v.val < 4 then 0 else if v.val < 7 then 1 else if v.val < 10 then 2 else 3

def opposite (i : Part) : Part := ![1, 0, 3, 2] i

def pair (a b u v : Vertex) : Prop :=
  (u = a ∧ v = b) ∨ (u = b ∧ v = a)

def edge (u v : Vertex) : Prop :=
  part v = opposite (part u) ∨
    pair 4 7 u v ∨ pair 4 10 u v ∨ pair 0 7 u v ∨ pair 1 10 u v

instance : DecidableRel edge := fun u v => by
  unfold edge pair
  infer_instance

private theorem edge_symm : ∀ u v : Vertex, edge u v → edge v u := by decide +kernel
private theorem edge_irrefl : ∀ u : Vertex, ¬ edge u u := by decide +kernel

def graph : SimpleGraph Vertex :=
  ⟨edge, ⟨edge_symm⟩, ⟨edge_irrefl⟩⟩

instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel edge)

private theorem opposite_involution (p : Part) : opposite (opposite p) = p := by
  fin_cases p <;> rfl

private theorem adjacency_of_opposite {u v : Vertex} (h : part v = opposite (part u)) :
    graph.Adj u v := Or.inl h

theorem graph_connected : graph.Connected := by
  apply graph.connected_iff_exists_forall_reachable.mpr
  refine ⟨0, ?_⟩
  have h04 : graph.Reachable 0 4 := (show graph.Adj 0 4 by decide).reachable
  have h07 : graph.Reachable 0 7 := (show graph.Adj 0 7 by decide).reachable
  have h010 : graph.Reachable 0 10 := h04.trans (show graph.Adj 4 10 by decide).reachable
  intro v
  fin_cases v
  · exact .rfl
  · exact h04.trans (show graph.Adj 4 1 by decide).reachable
  · exact h04.trans (show graph.Adj 4 2 by decide).reachable
  · exact h04.trans (show graph.Adj 4 3 by decide).reachable
  · exact h04
  · exact (show graph.Adj 0 5 by decide).reachable
  · exact (show graph.Adj 0 6 by decide).reachable
  · exact h07
  · exact h010.trans (show graph.Adj 10 8 by decide).reachable
  · exact h010.trans (show graph.Adj 10 9 by decide).reachable
  · exact h010
  · exact h07.trans (show graph.Adj 7 11 by decide).reachable
  · exact h07.trans (show graph.Adj 7 12 by decide).reachable

def threeColor : Vertex → Fin 3 := ![2, 1, 1, 1, 0, 0, 0, 1, 1, 1, 2, 2, 2]

private theorem threeColor_proper :
    ∀ u v, graph.Adj u v → threeColor u ≠ threeColor v := by decide +kernel

private def triangle : Fin 3 → Vertex := ![4, 7, 10]

private theorem triangle_adj :
    ∀ i j, i ≠ j → graph.Adj (triangle i) (triangle j) := by decide +kernel

theorem chromatic_three : graph.chromaticNumber = 3 := by
  change graph.chromaticNumber = (2 : ℕ∞) + 1
  apply chromaticNumber_eq_iff_colorable_not_colorable.mpr
  refine ⟨⟨Coloring.mk threeColor (fun h => threeColor_proper _ _ h)⟩, ?_⟩
  rintro ⟨c⟩
  have hi := c.injective_comp_of_pairwise_adj triangle (fun _ _ h => triangle_adj _ _ h)
  have hn := Fintype.card_le_of_injective _ hi
  simp at hn

private def anchor (p : Part) : Vertex := ![2, 5, 8, 11] p
private def spare (p : Part) : Vertex := ![3, 6, 9, 12] p

private theorem clean_pairs : ∀ p : Part,
    part (anchor p) = p ∧ part (spare p) = p ∧ anchor p ≠ spare p ∧
      (∀ w, graph.Adj (anchor p) w ↔ part w = opposite p) ∧
      (∀ w, graph.Adj (spare p) w ↔ part w = opposite p) := by decide +kernel

private theorem distinct_parts_touch : ∀ p q : Part, p ≠ q →
    ∃ u v : Vertex, part u = p ∧ part v = q ∧ graph.Adj u v := by decide +kernel

private theorem part_proper : ∀ u v, graph.Adj u v → part u ≠ part v := by decide +kernel

def fourColoring : graph.Coloring (Fin 4) :=
  Coloring.mk part (fun h => part_proper _ _ h)

theorem four_is_irc : IRC fourColoring := by
  constructor
  · intro p
    exact ⟨anchor p, (clean_pairs p).1⟩
  · intro S hS u hu
    have hi : Set.InjOn part S := rainbow_inj hS
    let p := opposite (part u)
    obtain ⟨ha, hb, hne, haClean, hbClean⟩ := clean_pairs p
    have hop : opposite p = part u := opposite_involution _
    have hex : ∃ w : Vertex, w ∉ S ∧
        (∀ t, graph.Adj w t ↔ part t = opposite p) := by
      by_cases hw : anchor p ∈ S
      · refine ⟨spare p, ?_, hbClean⟩
        intro hs
        exact hne (hi hw hs (ha.trans hb.symm))
      · exact ⟨anchor p, hw, haClean⟩
    obtain ⟨w, hw, hc⟩ := hex
    refine ⟨w, Or.inr ((hc u).mpr hop.symm).symm, ?_⟩
    intro v hv hne' hvw
    rcases hvw with h | h
    · exact hw (h.symm ▸ hv)
    · exact hne' (hi hv hu (((hc v).mp h.symm).trans hop))

/-- The closed-neighborhood obstruction forces each original part to be monochromatic. -/
theorem anchor_forces_part_color {k : ℕ} {color : graph.Coloring (Fin k)}
    (hirc : IRC color) (v : Vertex) : color v = color (anchor (part v)) := by
  classical
  let p := part v
  let u := anchor p
  let t := anchor (opposite p)
  have hp : part u = p := (clean_pairs p).1
  have ht : part t = opposite p := (clean_pairs (opposite p)).1
  have hut : graph.Adj u t := adjacency_of_opposite (ht.trans (congrArg opposite hp.symm))
  have hvt : graph.Adj v t := adjacency_of_opposite ht
  change color v = color u
  by_contra hvu
  have hutColor := color.valid hut
  have hvtColor := color.valid hvt
  have htu : t ≠ u := fun h => hutColor (congrArg color h.symm)
  let S : Set Vertex := {u, v, t}
  have hi : Set.InjOn color S := by
    intro x hx y hy heq
    change x = u ∨ x = v ∨ x = t at hx
    change y = u ∨ y = v ∨ y = t at hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | rfl | exact (hvu heq).elim | exact (hvu heq.symm).elim |
        exact (hutColor heq).elim | exact (hutColor heq.symm).elim |
        exact (hvtColor heq).elim | exact (hvtColor heq.symm).elim
  obtain ⟨R, hSR, hR⟩ := rainbow_extend hirc.1 hi
  obtain ⟨w, huw, hprivate⟩ := hirc.2 R hR u (hSR (Or.inl rfl))
  rcases huw with h | h
  · exact hprivate t (hSR (Or.inr (Or.inr rfl))) htu (Or.inr (h.symm ▸ hut.symm))
  · have hw : part w = opposite p := ((clean_pairs p).2.2.2.1 w).mp h
    have hvne : v ≠ u := fun e => hvu (congrArg color e)
    exact hprivate v (hSR (Or.inr (Or.inl rfl))) hvne
      (Or.inr (adjacency_of_opposite hw))

theorem at_least_four {k : ℕ} {color : graph.Coloring (Fin k)}
    (hirc : IRC color) : 4 ≤ k := by
  let f (i : Part) := color (anchor i)
  have hi : Function.Injective f := by
    intro i j heq
    by_contra hij
    obtain ⟨u, v, hu, hv, hadj⟩ := distinct_parts_touch i j hij
    apply color.valid hadj
    rw [anchor_forces_part_color hirc u, anchor_forces_part_color hirc v, hu, hv]
    exact heq
  simpa using Fintype.card_le_of_injective f hi

theorem no_three_irc : ¬ ∃ color : graph.Coloring (Fin 3), IRC color := by
  rintro ⟨_, h⟩
  exact (by decide : ¬ 4 ≤ 3) (at_least_four h)

/-- The prescribed graph refutes the exact published assertion. -/
theorem result : ¬ claim := by
  intro h
  obtain ⟨n, hn, color, hIRC⟩ := h Vertex graph graph_connected
    ⟨4, fourColoring, four_is_irc⟩
  have hn' : (n : ℕ∞) = (3 : ℕ∞) := hn.symm.trans chromatic_three
  have he : n = 3 := by exact_mod_cast hn'
  subst n
  exact no_three_irc ⟨color, hIRC⟩

end KalarkopIRC

#print axioms KalarkopIRC.graph_connected
#print axioms KalarkopIRC.chromatic_three
#print axioms KalarkopIRC.four_is_irc
#print axioms KalarkopIRC.at_least_four
#print axioms KalarkopIRC.result
