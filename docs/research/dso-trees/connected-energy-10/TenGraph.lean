import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation

namespace D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation.Ten

open Matrix

abbrev Side := Fin 5
abbrev Node := Side ⊕ Side

def e10 : Fin 10 ≃ Node := (finSumFinEquiv (m := 5) (n := 5)).symm

/-- The first four vertices of each side form an eight-cycle.
The last vertex on either side sees the entire other side. -/
def linked (i j : Side) : Prop :=
  i = 4 ∨ j = 4 ∨ (i.val + j.val) % 4 ≤ 1

instance : DecidableRel linked := fun i j => by unfold linked; infer_instance

def edge : Node → Node → Prop
  | .inl i, .inr j => linked i j
  | .inr j, .inl i => linked i j
  | _, _ => False

instance edgeDec : DecidableRel edge := by
  rintro (i|j) (r|s) <;> simp only [edge] <;> infer_instance

def G : SimpleGraph (Fin 10) where
  Adj i j := edge (e10 i) (e10 j)
  symm := ⟨by
    intro i j
    generalize e10 i = x
    generalize e10 j = y
    cases x <;> cases y <;> simp [edge]⟩
  loopless := ⟨by
    intro i
    generalize e10 i = x
    cases x <;> simp [edge]⟩

instance decG : DecidableRel G.Adj :=
  fun i j => edgeDec (e10 i) (e10 j)

theorem adjacency (i j : Node) :
    G.Adj (e10.symm i) (e10.symm j) ↔ edge i j := by
  change edge (e10 (e10.symm i)) (e10 (e10.symm j)) ↔ _
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem has_edge : ∃ i j, G.Adj i j :=
  ⟨e10.symm (.inl 4),e10.symm (.inr 4),(adjacency _ _).mpr (by decide)⟩

theorem connected : G.Connected := by
  have allR (j : Side) : G.Adj (e10.symm (.inl 4)) (e10.symm (.inr j)) :=
    (adjacency _ _).mpr (Or.inl rfl)
  have allL (i : Side) : G.Adj (e10.symm (.inl i)) (e10.symm (.inr 4)) :=
    (adjacency _ _).mpr (Or.inr (Or.inl rfl))
  have reach (u : Node) : G.Reachable (e10.symm (.inl 4)) (e10.symm u) := by
    cases u with
    | inl i => exact (allR 4).reachable.trans (allL i).reachable.symm
    | inr j => exact (allR j).reachable
  refine ⟨?_⟩
  intro x y
  simpa using (reach (e10 x)).symm.trans (reach (e10 y))

noncomputable def a : ℝ := Real.sqrt 2 / 2
noncomputable def b : ℝ := Real.sqrt 34 / 8

noncomputable def B : Matrix Side Side ℝ :=
  !![a,a,0,0,b;
     a,0,0,a,b;
     0,0,a,a,b;
     0,a,a,0,b;
     b,b,b,b,a]

theorem transpose_B : Bᵀ = B := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

def deg (i : Side) : ℕ := if i=4 then 5 else 3

theorem leftDeg (i : Side) : G.degree (e10.symm (.inl i)) = deg i := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    Finset.card_filter, ← Equiv.sum_comp e10.symm, Fintype.sum_sum_type]
  simp only [adjacency, edge]
  fin_cases i <;> decide +kernel

theorem rightDeg (i : Side) : G.degree (e10.symm (.inr i)) = deg i := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    Finset.card_filter, ← Equiv.sum_comp e10.symm,Fintype.sum_sum_type]
  simp only [adjacency, edge]
  fin_cases i <;> decide +kernel

private noncomputable def wt (i j : Side) : ℝ :=
  if i = 4 ∧ j = 4 then a else if i = 4 ∨ j = 4 then b else a

private theorem weight (i j : Side) :
    Real.sqrt (((deg i : ℝ)) ^ 2 + ((deg j : ℝ)) ^ 2) /
      ((deg i : ℝ) + (deg j : ℝ)) = wt i j := by
  by_cases hi : i=4 <;> by_cases hj : j=4
  · simp only [wt, deg, hi, hj, ite_true, and_self, a]
    norm_num
    rw [show (50 : ℝ) = 5^2 * 2 by norm_num,Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
    ring
  · simp [wt, deg, hi, hj, b]
    norm_num
  · simp [wt, deg, hi, hj, b]
    norm_num
  · simp only [wt,deg, hi,hj, ite_false, and_self, or_self, a]
    norm_num
    rw [show (18 : ℝ) = 3^2 * 2 by norm_num,Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
    ring

private theorem leftRight (i j : Side) :
    diminishedSomborMatrix G (e10.symm (.inl i)) (e10.symm (.inr j)) = B i j := by
  unfold diminishedSomborMatrix
  rw [if_congr (adjacency _ _) rfl rfl, leftDeg, rightDeg, weight]
  change (if linked i j then wt i j else 0) = B i j
  fin_cases i <;> fin_cases j <;> rfl

theorem entries : (diminishedSomborMatrix G).submatrix e10.symm e10.symm =
    Matrix.fromBlocks 0 B B 0 := by
  ext i j
  rw [Matrix.submatrix_apply]
  cases i <;> cases j
  · simp [diminishedSomborMatrix,adjacency,edge]
  · exact leftRight _ _
  · rename_i i j
    have h : diminishedSomborMatrix G (e10.symm (.inr i)) (e10.symm (.inl j)) =
        diminishedSomborMatrix G (e10.symm (.inl j)) (e10.symm (.inr i)) := by
      simp only [diminishedSomborMatrix,G.adj_comm,add_comm]
    rw [h,leftRight]
    exact congrFun (congrFun transpose_B i) j
  · simp [diminishedSomborMatrix,adjacency,edge]

theorem entriesT : (diminishedSomborMatrix G).submatrix e10.symm e10.symm =
    Matrix.fromBlocks 0 B Bᵀ 0 := by rw [transpose_B,entries]

#print axioms entries
#print axioms connected
#print axioms has_edge

end D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation.Ten
