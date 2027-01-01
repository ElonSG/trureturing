import ClowDegeneracy
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace ClowDegeneracy

private theorem degenerate_mono {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d e : ℕ} {S : Finset V} (h : Degenerate G d S)
    (hde : d ≤ e) : Degenerate G e S := by
  intro T hTS hT
  obtain ⟨v, hv, hdeg⟩ := h T hTS hT
  exact ⟨v, hv, hdeg.trans hde⟩

private def five : Finset (Fin 7) := {0, 1, 2, 3, 4}

private theorem five_forward (v : Fin 7) :
    (five.filter (fun w => v ≤ w ∧ witness.Adj v w)).card ≤ 2 := by
  revert v
  decide

private theorem five_two : Degenerate witness 2 five := by
  intro T hTS hT
  let v := T.min' hT
  refine ⟨v, T.min'_mem hT, (Finset.card_le_card ?_).trans (five_forward v)⟩
  intro w hw
  obtain ⟨hwT, hed⟩ := Finset.mem_filter.mp hw
  exact Finset.mem_filter.mpr ⟨hTS hwT, T.min'_le w hwT, hed⟩

/-- The least degeneracy bound for the entire graph. -/
def ExactDegeneracy {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) : Prop :=
  IsLeast {d : ℕ | Degenerate G d Finset.univ} k

/-- The maximum order of an induced subgraph of degeneracy at most d. -/
noncomputable def alpha {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) : ℕ := by
  classical
  exact (Finset.univ.powerset.filter (Degenerate G d)).sup Finset.card

/-- The infimum in the source over all finite graphs of exact degeneracy k. -/
def ratios (d k : ℕ) : Set ℝ :=
  {r | ∃ (n : ℕ) (_ : 0 < n) (G : SimpleGraph (Fin n)) (adj : DecidableRel G.Adj),
    @ExactDegeneracy (Fin n) _ _ G adj k ∧
    r = ((@alpha (Fin n) _ _ G adj d : ℕ) : ℝ) / n}

def claim : Prop :=
  ∀ k d : ℕ, 3 ≤ k → d < k → sInf (ratios d k) = (d + 1 : ℝ) / (k + 1)

private theorem witness_exact : ExactDegeneracy witness 3 := by
  refine ⟨witness_three, ?_⟩
  intro d hd
  by_contra! h
  exact witness_not_two (degenerate_mono hd (by omega : d ≤ 2))

private theorem alpha_witness : alpha witness 2 = 5 := by
  classical
  unfold alpha
  apply le_antisymm
  · apply Finset.sup_le
    intro S hS
    exact witness_no_large_two S (Finset.mem_filter.mp hS).2
  · have hmem : five ∈ Finset.univ.powerset.filter (Degenerate witness 2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), five_two⟩
    have hfive : five.card = 5 := by decide
    exact hfive ▸ Finset.le_sup (f := Finset.card) hmem

private theorem ratios_bddBelow (d k : ℕ) : BddBelow (ratios d k) := by
  refine ⟨0, ?_⟩
  rintro r ⟨n, hn, G, adj, _, rfl⟩
  positivity

theorem result : ¬ claim := by
  intro h
  have hr : (5 / 7 : ℝ) ∈ ratios 2 3 := by
    refine ⟨7, by decide, witness, inferInstance, witness_exact, ?_⟩
    rw [alpha_witness]
    norm_num
  have hle := csInf_le (ratios_bddBelow 2 3) hr
  rw [h 3 2 (by decide) (by decide)] at hle
  norm_num at hle

end ClowDegeneracy

#print axioms ClowDegeneracy.result
