import Moments5
import Incidence5
import Task5Degree
import Mathlib.Tactic.FieldSimp

namespace Task5
open Matrix D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation

private theorem point_block (p : Pts) (b : Col) :
    3*diminishedSomborMatrix G (Fin.castAdd 118 p) (Fin.natAdd 128 b) = B p b := by
  have had : G.Adj (Fin.castAdd 118 p) (Fin.natAdd 128 b) ↔ inBlock p.val (128+b.val) = true := by
    change (_ ∨ _) ↔ _
    simp only [Fin.val_castAdd,Fin.val_natAdd,p.isLt,show 128 ≤ 128+b.val by omega,
      show ¬128+b.val<128 by omega,true_and,false_and,or_false]
  rw [diminishedSomborMatrix,degree_point _ p.isLt,degree_block _ (by simp)]
  simp only [Fin.val_natAdd,had,B,show 128+b.val<136 ↔ b.val<8 by omega,
    show 128+b.val<232 ↔ b.val<104 by omega]
  by_cases h : inBlock p.val (128+b.val) = true
  · rw [ite_eq_left h,ite_eq_left h]
    by_cases ha : b.val < 8
    · rw [ite_eq_left ha,ite_eq_left ha]
      norm_num
      rw [show (1280:ℝ) = 16^2*5 by norm_num,Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
      ring
    rw [ite_eq_right ha,ite_eq_right ha]
    by_cases hb : b.val < 104
    · rw [ite_eq_left hb,ite_eq_left hb]
      norm_num
      rw [show (2048:ℝ) = 32^2*2 by norm_num,Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
      ring
    rw [ite_eq_right hb,ite_eq_right hb]
    norm_num
    rw [show (5120:ℝ) = 32^2*5 by norm_num,Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
    ring
  simp [h]

theorem graph_bridge : Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm
    ((3:ℝ) • diminishedSomborMatrix G) = W5 B := by
  ext i j
  simp only [Matrix.reindex_apply,Equiv.symm_symm,Matrix.submatrix_apply,Matrix.smul_apply,
    smul_eq_mul,W5]
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      have h : ¬ G.Adj (Fin.castAdd 118 i) (Fin.castAdd 118 j) := by
        rintro (⟨_,h,_⟩|⟨_,h,_⟩) <;> simp at h <;> omega
      rw [finSumFinEquiv_apply_left,finSumFinEquiv_apply_left]
      simp [diminishedSomborMatrix,h]
    | inr j => exact point_block _ _
  | inr i =>
    cases j with
    | inl j =>
      rw [Matrix.fromBlocks_apply₂₁,Matrix.transpose_apply,finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right,← point_block]
      simp only [diminishedSomborMatrix,G.adj_comm,add_comm]
    | inr j =>
      have h : ¬ G.Adj (Fin.natAdd 128 i) (Fin.natAdd 128 j) := by
        rintro (⟨h,_,_⟩|⟨h,_,_⟩) <;> simp at h
      rw [finSumFinEquiv_apply_right,finSumFinEquiv_apply_right]
      simp [diminishedSomborMatrix,h]

#print axioms graph_bridge
end Task5
