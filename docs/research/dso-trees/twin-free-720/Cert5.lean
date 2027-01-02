import Task5Graph
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Task5
open Matrix
abbrev Pts := Fin 128
abbrev Col := Fin 118
abbrev V246 := Pts ⊕ Col
noncomputable section

def partition (d : ℕ) : Matrix Pts Pts ℝ :=
  fun i j => if label i d = label j d then 1 else 0
def J : Matrix Pts Pts ℝ := fun _ _ => 1
def U := partition 0
def D : Matrix Pts Pts ℝ := ∑ k : Fin 24, partition (k.val+1)

structure Counts : Prop where
  du : D * U = (96 : ℝ) • J
  dd : D * D = (32 : ℝ) • D + (4416 : ℝ) • J
  uu : U * U = (16 : ℝ) • U
  dj : D * J = (768 : ℝ) • J
  uj : U * J = (16 : ℝ) • J

theorem sym_part (d : ℕ) : (partition d)ᵀ = partition d := by
  ext i j
  simp only [Matrix.transpose_apply,partition,eq_comm]

theorem sym_d : Dᵀ = D := by
  simp [D,Matrix.transpose_sum,sym_part]

def mix (a b c : ℝ) : Matrix Pts Pts ℝ := a • J + b • U + c • D
theorem mix_mul (h : Counts) (a b c x y z : ℝ) :
    mix a b c * mix x y z =
    mix (128*a*x + 16*(a*y+b*x) + 768*(a*z+c*x) + 96*(b*z+c*y) + 4416*c*z)
      (16*b*y) (32*c*z) := by
  have jj : J * J = (128:ℝ) • J := by ext; simp [J,Matrix.mul_apply]
  have jt : Jᵀ = J := rfl
  have ut : Uᵀ = U := sym_part _
  have ju := congrArg Matrix.transpose h.uj
  have jd := congrArg Matrix.transpose h.dj
  have ud := congrArg Matrix.transpose h.du
  simp only [Matrix.transpose_mul,Matrix.transpose_smul,jt,ut,sym_d] at ju jd ud
  unfold mix
  simp only [Matrix.mul_add, Matrix.add_mul,Matrix.smul_mul,Matrix.mul_smul,
    h.du,h.dd,h.uu,h.dj,h.uj,jj,ju,jd,ud,smul_add,smul_smul]
  ext i j
  simp only [Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
  ring

theorem tr_mix (a b c : ℝ) : (mix a b c).trace = 128*(a+b+24*c) := by
  have hd (i : Pts) : D i i = 24 := by
    simp [D,Matrix.sum_apply,partition]
  simp [trace,mix,diag_apply,hd,J,U,partition,Pts]
  ring

end
end Task5
