import B135
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
open scoped Matrix

namespace D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation

noncomputable def e135 : Fin 135 ≃ Node :=
  Fintype.equivOfCardEq (by simp [Node,Hub,Tip])

private def edge : Node → Node → Prop
  | .inl h, .inr (.inl t) => h.1 = t.1
  | .inl _, .inr (.inr _) => True
  | .inr (.inl t), .inl h => h.1 = t.1
  | .inr (.inr _), .inl _ => True
  | _, _ => False

private instance edgeDec : DecidableRel edge := by
  rintro (i|j|g) (x|y|z) <;> simp only [edge] <;> infer_instance

def G135 : SimpleGraph (Fin 135) where
  Adj i j := edge (e135 i) (e135 j)
  symm := ⟨by
    intro i j
    generalize e135 i = u
    generalize e135 j = v
    rcases u with u|u|u <;> rcases v with v|v|v <;> simp [edge]⟩
  loopless := ⟨by
    intro i
    generalize e135 i = u
    rcases u with u|u|u <;> simp [edge]⟩

noncomputable instance decG135 : DecidableRel G135.Adj :=
  fun i j => edgeDec (e135 i) (e135 j)

private theorem adjacency (i j : Node) :
    G135.Adj (e135.symm i) (e135.symm j) ↔ edge i j := by
  change edge (e135 (e135.symm i)) (e135 (e135.symm j)) ↔ _
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem has_edge : ∃ i j, G135.Adj i j :=
  ⟨e135.symm (.inl (0,0)),e135.symm (.inr (.inr 0)),(adjacency _ _).mpr trivial⟩

private theorem degree_sum (i : Node) :
    G135.degree (e135.symm i) = ∑ j : Node, if edge i j then 1 else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,SimpleGraph.neighborFinset_eq_filter,
    Finset.card_filter,← Equiv.sum_comp e135.symm]
  simp only [adjacency]

theorem hub_degree (i : Hub) : G135.degree (e135.symm (.inl i)) = 30 := by
  rw [degree_sum,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type (α₁:=Fin 6) (α₂:=Fin 9)]
  simp [edge,apply_ite Finset.card]


theorem tip_degree (j : Fin 6 × Fin 9) :
    G135.degree (e135.symm (.inr (.inl j))) = 10 := by
  rw [degree_sum,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp [edge,apply_ite Finset.card]


theorem global_degree (j : Fin 21) :
    G135.degree (e135.symm (.inr (.inr j))) = 60 := by
  rw [degree_sum,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [edge,Hub]

private theorem hub_tip (i : Hub) (j : Tip) :
    diminishedSomborMatrix G135 (e135.symm (.inl i)) (e135.symm (.inr j)) = B i j := by
  unfold diminishedSomborMatrix
  rw [if_congr (adjacency _ _) rfl rfl]
  cases j with
  | inl t =>
    simp only [edge,B,hub_degree,tip_degree]
    split
    · norm_num
      rw [show (1000 : ℝ) = 10^2*10 by norm_num,Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
      ring
    · rfl
  | inr g =>
    simp only [edge,B,hub_degree,global_degree,ite_true]
    norm_num
    rw [show (4500 : ℝ) = 30^2*5 by norm_num,Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    ring

private theorem symm_entry {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i j) :
    diminishedSomborMatrix G i j = diminishedSomborMatrix G j i := by
  simp only [diminishedSomborMatrix,G.adj_comm,add_comm]

theorem entries : (diminishedSomborMatrix G135).submatrix e135.symm e135.symm =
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
      have hh : ¬ G135.Adj (e135.symm (.inr t)) (e135.symm (.inr s)) := by
        rw [adjacency]
        cases t <;> cases s <;> simp [edge]
      simp [diminishedSomborMatrix,hh]

#print axioms entries
#print axioms has_edge
end D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation
