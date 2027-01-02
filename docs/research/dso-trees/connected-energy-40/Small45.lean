import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation

namespace D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation
namespace Small45
open Matrix

abbrev Hub := Fin 5 × Fin 4
abbrev Tip := (Fin 5 × Fin 4) ⊕ Fin 5
abbrev Node := Hub ⊕ Tip

noncomputable def B : Matrix Hub Tip ℝ :=
  fun i j => match j with
    | .inl t => if i.1 = t.1 then Real.sqrt 5 / 3 else 0
    | .inr g => if i.1 = g then 0 else Real.sqrt 5 / 3

end Small45
end D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation

namespace D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation
namespace Small45
open Matrix

noncomputable def e45 : Fin 45 ≃ Node :=
  Fintype.equivOfCardEq (by simp [Node,Hub,Tip])

private def edge : Node → Node → Prop
  | .inl h, .inr (.inl t) => h.1 = t.1
  | .inl h, .inr (.inr g) => h.1 ≠ g
  | .inr (.inl t), .inl h => h.1 = t.1
  | .inr (.inr g), .inl h => h.1 ≠ g
  | _, _ => False

private instance edgeDec : DecidableRel edge := by
  rintro (i|j|g) (x|y|z) <;> simp only [edge] <;> infer_instance

def G45 : SimpleGraph (Fin 45) where
  Adj i j := edge (e45 i) (e45 j)
  symm := ⟨by
    intro i j
    generalize e45 i = u
    generalize e45 j = v
    rcases u with u|u|u <;> rcases v with v|v|v <;> simp [edge]⟩
  loopless := ⟨by
    intro i
    generalize e45 i = u
    rcases u with u|u|u <;> simp [edge]⟩

noncomputable instance decG45 : DecidableRel G45.Adj :=
  fun i j => edgeDec (e45 i) (e45 j)

private theorem adjacency (i j : Node) :
    G45.Adj (e45.symm i) (e45.symm j) ↔ edge i j := by
  change edge (e45 (e45.symm i)) (e45 (e45.symm j)) ↔ _
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem has_edge : ∃ i j, G45.Adj i j :=
  ⟨e45.symm (.inl (0,0)),e45.symm (.inr (.inr 1)),(adjacency _ _).mpr (by decide)⟩

private theorem degree_sum (i : Node) :
    G45.degree (e45.symm i) = ∑ j : Node, if edge i j then 1 else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,SimpleGraph.neighborFinset_eq_filter,
    Finset.card_filter,← Equiv.sum_comp e45.symm]
  simp only [adjacency]

theorem hub_degree (i : Hub) : G45.degree (e45.symm (.inl i)) = 8 := by
  rw [degree_sum,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type (α₁:=Fin 5) (α₂:=Fin 4)]
  simp [edge,Fin.sum_univ_succ]
  rcases i with ⟨u,v⟩
  revert v; fin_cases u <;> decide +kernel


theorem tip_degree (j : Fin 5 × Fin 4) :
    G45.degree (e45.symm (.inr (.inl j))) = 4 := by
  rw [degree_sum,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp [edge,apply_ite Finset.card]


theorem global_degree (j : Fin 5) :
    G45.degree (e45.symm (.inr (.inr j))) = 16 := by
  rw [degree_sum,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type (α₁:=Fin 5) (α₂:=Fin 4)]
  simp [edge,Fin.sum_univ_succ]
  fin_cases j <;> decide +kernel


private theorem hub_tip (i : Hub) (j : Tip) :
    diminishedSomborMatrix G45 (e45.symm (.inl i)) (e45.symm (.inr j)) = B i j := by
  unfold diminishedSomborMatrix
  rw [if_congr (adjacency _ _) rfl rfl]
  cases j with
  | inl t =>
    simp only [edge,B,hub_degree,tip_degree]
    split
    · norm_num
      rw [show (80 : ℝ) = 4^2*5 by norm_num,Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
      ring
    · rfl
  | inr g =>
    simp only [edge,B,hub_degree,global_degree]
    split
    next =>
      norm_num
      rw [show (320 : ℝ) = 8^2*5 by norm_num,Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
      ring
    next h => simp [h]
private theorem symm_entry {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i j) :
    diminishedSomborMatrix G i j = diminishedSomborMatrix G j i := by
  simp only [diminishedSomborMatrix,G.adj_comm,add_comm]

theorem entries : (diminishedSomborMatrix G45).submatrix e45.symm e45.symm =
    Matrix.fromBlocks 0 B Bᵀ 0 := by
  ext i j
  rw [Matrix.submatrix_apply]
  cases i with
  | inl x =>
    cases j with
    | inl y => simp [diminishedSomborMatrix,adjacency,edge]
    | inr t => exact hub_tip x t
  | inr t =>
    cases j with
    | inl x =>
      rw [symm_entry]

      exact hub_tip x t
    | inr s =>
      have hh : ¬ G45.Adj (e45.symm (.inr t)) (e45.symm (.inr s)) := by
        rw [adjacency]
        cases t <;> cases s <;> simp [edge]
      simp [diminishedSomborMatrix,hh]

#print axioms entries
#print axioms has_edge

theorem connected : G45.Connected := by
  have hubs (i j : Hub) : G45.Reachable (e45.symm (.inl i)) (e45.symm (.inl j)) := by
    obtain ⟨k,hik,hjk⟩ : ∃ k : Fin 5, i.1 ≠ k ∧ j.1 ≠ k := by
      have h : ∀ a b : Fin 5, ∃ k : Fin 5, a ≠ k ∧ b ≠ k := by decide +kernel
      exact h i.1 j.1
    exact (SimpleGraph.Adj.reachable ((adjacency (.inl i) (.inr (.inr k))).mpr hik)).trans
      (SimpleGraph.Adj.reachable ((adjacency (.inr (.inr k)) (.inl j)).mpr hjk))
  have hp (x : Node) : G45.Reachable (e45.symm (.inl (0,0))) (e45.symm x) := by
    rcases x with i|t|g
    · exact hubs _ _
    · exact (hubs _ ⟨t.1,0⟩).trans ((adjacency (.inl (t.1,0)) (.inr (.inl t))).mpr rfl).reachable
    · have h : ∀ a : Fin 5, ∃ b, b ≠ a := by decide +kernel
      obtain ⟨b,hb⟩ := h g
      exact (hubs _ ⟨b,0⟩).trans ((adjacency (.inl (b,0)) (.inr (.inr g))).mpr hb).reachable
  refine ⟨?_⟩
  intro i j
  simpa using (hp (e45 i)).symm.trans (hp (e45 j))

end Small45
end D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation
