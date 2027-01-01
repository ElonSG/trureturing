import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

namespace ClowDegeneracy

/-- Every nonempty induced subgraph on a finite vertex set has a
vertex with at most d neighbors in that set. -/
def Degenerate {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (S : Finset V) : Prop :=
  ∀ T ⊆ S, T.Nonempty → ∃ v ∈ T, (T.filter (G.Adj v)).card ≤ d

/-- Labels 0,1,2 are v₁,v₂,v₃ and labels 3,4,5,6 are c₀,c₁,c₂,c₃. -/
private def edgeBool (x y : Fin 7) : Bool :=
  let i := min x.val y.val
  let j := max x.val y.val
  i < j && (j < 3 || 3 ≤ i ||
    (i == 0 && j == 6) ||
    (i == 1 && (j == 4 || j == 5)) ||
    (i == 2 && (j == 3 || j == 5 || j == 6)))

def witness : SimpleGraph (Fin 7) where
  Adj x y := edgeBool x y = true
  symm := by
    constructor
    change ∀ x y : Fin 7, edgeBool x y = true → edgeBool y x = true
    decide
  loopless := by
    constructor
    change ∀ x : Fin 7, ¬ edgeBool x x = true
    decide

instance : DecidableRel witness.Adj :=
  fun x y => inferInstanceAs (Decidable (edgeBool x y = true))

private theorem forward_degree (v : Fin 7) :
    (Finset.univ.filter (fun w : Fin 7 => v ≤ w ∧ witness.Adj v w)).card ≤ 3 := by
  revert v
  decide

theorem witness_three : Degenerate witness 3 Finset.univ := by
  intro T _ hT
  let v := T.min' hT
  refine ⟨v, T.min'_mem hT, (Finset.card_le_card ?_).trans (forward_degree v)⟩
  intro w hw
  obtain ⟨hwT, hed⟩ := Finset.mem_filter.mp hw
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.min'_le w hwT, hed⟩

private def core (v : Fin 7) : Finset (Fin 7) :=
  if v == 6 then {1, 2, 3, 4, 5}
  else if v.val < 3 then {3, 4, 5, 6}
  else Finset.univ.erase v

private theorem core_valid (v : Fin 7) :
    (core v).Nonempty ∧ v ∉ core v ∧
    ∀ w : Fin 7, w ∈ core v → 3 ≤ ((core v).filter (witness.Adj w)).card := by
  revert v
  decide

theorem witness_no_large_two (S : Finset (Fin 7)) (hS : Degenerate witness 2 S) :
    S.card ≤ 5 := by
  by_contra! hcard
  have hsub : ∃ v : Fin 7, Finset.univ.erase v ⊆ S := by
    by_cases hu : S = Finset.univ
    · exact ⟨0, by rw [hu]; exact Finset.subset_univ _⟩
    · obtain ⟨v, _, hv⟩ := Finset.exists_of_ssubset
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hu⟩)
      refine ⟨v, ?_⟩
      have hSv : S ⊆ Finset.univ.erase v := fun w hw =>
        Finset.mem_erase.mpr ⟨fun he => hv (he ▸ hw), Finset.mem_univ _⟩
      have hvcard : (Finset.univ.erase v).card = 6 := by simp
      exact (Finset.eq_of_subset_of_card_le hSv (by omega)).ge
  obtain ⟨v, hvs⟩ := hsub
  obtain ⟨hne, hnot, hdegree⟩ := core_valid v
  have hcore : core v ⊆ S := by
    intro w hw
    apply hvs
    exact Finset.mem_erase.mpr ⟨fun he => hnot (he ▸ hw), Finset.mem_univ _⟩
  obtain ⟨w, hw, hsmall⟩ := hS (core v) hcore hne
  have hlarge := hdegree w hw
  omega

theorem witness_not_two : ¬ Degenerate witness 2 Finset.univ := by
  intro h
  have hbound := witness_no_large_two Finset.univ h
  simp at hbound

end ClowDegeneracy

#print axioms ClowDegeneracy.witness_three
#print axioms ClowDegeneracy.witness_no_large_two
#print axioms ClowDegeneracy.witness_not_two
