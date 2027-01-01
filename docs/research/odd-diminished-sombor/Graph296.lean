import B296
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
open scoped Matrix

namespace D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation

noncomputable def e296 : Fin 296 ≃ Node :=
  Fintype.equivOfCardEq (by simp [Node,Hub,Tip])

private def edge : Node → Node → Prop
  | .inl h, .inr (.inl t) => h.1 = t.1
  | .inl _, .inr (.inr _) => True
  | .inr (.inl t), .inl h => h.1 = t.1
  | .inr (.inr _), .inl _ => True
  | _, _ => False

private instance edgeDec : DecidableRel edge := by
  rintro (i|j|g) (x|y|z) <;> simp only [edge] <;> infer_instance

def G296 : SimpleGraph (Fin 296) where
  Adj i j := edge (e296 i) (e296 j)
  symm := ⟨by
    intro i j
    generalize e296 i = u
    generalize e296 j = v
    rcases u with u|u|u <;> rcases v with v|v|v <;> simp [edge]⟩
  loopless := ⟨by
    intro i
    generalize e296 i = u
    rcases u with u|u|u <;> simp [edge]⟩

noncomputable instance decG296 : DecidableRel G296.Adj :=
  fun i j => edgeDec (e296 i) (e296 j)

private theorem adjacency (i j : Node) :
    G296.Adj (e296.symm i) (e296.symm j) ↔ edge i j := by
  change edge (e296 (e296.symm i)) (e296 (e296.symm j)) ↔ _
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem has_edge : ∃ i j, G296.Adj i j :=
  ⟨e296.symm (.inl (0,0)),e296.symm (.inr (.inr 0)),(adjacency _ _).mpr trivial⟩

private theorem degree_sum (i : Node) :
    G296.degree (e296.symm i) = ∑ j : Node, if edge i j then 1 else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,SimpleGraph.neighborFinset_eq_filter,
    Finset.card_filter,← Equiv.sum_comp e296.symm]
  simp only [adjacency]

theorem hub_degree (i : Hub) : G296.degree (e296.symm (.inl i)) = 12 := by
  rw [degree_sum,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type (α₁:=Fin 21) (α₂:=Fin 10)]
  simp [edge,apply_ite Finset.card]


theorem tip_degree (j : Fin 21 × Fin 10) :
    G296.degree (e296.symm (.inr (.inl j))) = 4 := by
  rw [degree_sum,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp [edge,apply_ite Finset.card]


theorem global_degree (j : Fin 2) :
    G296.degree (e296.symm (.inr (.inr j))) = 84 := by
  rw [degree_sum,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [edge,Hub]

private theorem hub_tip (i : Hub) (j : Tip) :
    diminishedSomborMatrix G296 (e296.symm (.inl i)) (e296.symm (.inr j)) = B i j := by
  unfold diminishedSomborMatrix
  rw [if_congr (adjacency _ _) rfl rfl]
  cases j with
  | inl t =>
    simp only [edge,B,hub_degree,tip_degree]
    split
    · norm_num
      rw [show (160 : ℝ) = 4^2*10 by norm_num,Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
      ring
    · rfl
  | inr g =>
    simp only [edge,B,hub_degree,global_degree,ite_true]
    norm_num
    rw [show (7200 : ℝ) = 60^2*2 by norm_num,Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    ring

private theorem symm_entry {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i j) :
    diminishedSomborMatrix G i j = diminishedSomborMatrix G j i := by
  simp only [diminishedSomborMatrix,G.adj_comm,add_comm]

theorem entries : (diminishedSomborMatrix G296).submatrix e296.symm e296.symm =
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
      have hh : ¬ G296.Adj (e296.symm (.inr t)) (e296.symm (.inr s)) := by
        rw [adjacency]
        cases t <;> cases s <;> simp [edge]
      simp [diminishedSomborMatrix,hh]

#print axioms entries
#print axioms has_edge
end D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation
