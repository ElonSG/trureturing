import Cert5
namespace Task5
open Matrix
noncomputable section
set_option autoImplicit false

abbrev Rect := Matrix Pts Col ℝ
def W5 (B : Rect) : Matrix V246 V246 ℝ := fromBlocks 0 B Bᵀ 0
def supp5 {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) : Prop :=
  A^10 + (3199744:ℝ) • A^6 = (6320:ℝ) • A^8 + (332697600:ℝ) • A^4

private theorem shift {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (X : Matrix ι κ ℝ) (Y : Matrix κ ι ℝ) (n : ℕ) :
    (Y*X)^(n+1) = Y * (X*Y)^n * X := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih,pow_succ]
    simp only [Matrix.mul_assoc]

variable (B : Rect) (h : Counts) (hg : B * Bᵀ = mix 15 25 (9/2))
include h hg

theorem gram_relation :
    (B * Bᵀ)^4 + (3199744:ℝ) • (B * Bᵀ)^2 =
    (6320:ℝ) • (B * Bᵀ)^3 + (332697600:ℝ) • (B * Bᵀ) := by
  rw [hg,pow_succ _ 3,pow_succ _ 2,sq,mix_mul h,mix_mul h,mix_mul h]
  ext i j
  simp only [mix,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

omit h hg in
theorem block_trace (m : ℕ) :
    ((W5 B)^(2*(m+1))).trace = 2 * ((B * Bᵀ)^(m+1)).trace := by
  have even (n : ℕ) : (W5 B)^(2*n) = fromBlocks ((B * Bᵀ)^n) 0 0 ((Bᵀ * B)^n) := by
    induction n with
    | zero => simp [Matrix.fromBlocks_one]
    | succ n ih =>
      rw [Nat.mul_succ,pow_add,ih,pow_succ (B * Bᵀ) n,pow_succ (Bᵀ * B) n]
      simp only [W5,sq,fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add]
  rw [even,shift B Bᵀ m,Matrix.trace, Fintype.sum_sum_type]
  have swap : (Bᵀ * (B * Bᵀ)^m * B).trace = ((B * Bᵀ)^(m+1)).trace := by
    rw [Matrix.trace_mul_cycle, ← pow_succ']
  change ((B * Bᵀ)^(m+1)).trace + (Bᵀ * (B * Bᵀ)^m * B).trace = _
  rw [swap,two_mul]

theorem moments5 :
    ((W5 B)^2).trace = 37888 ∧ ((W5 B)^4).trace = 71950336 ∧
      ((W5 B)^6).trace = 386725838848 := by
  rw [block_trace B 0,block_trace B 1,block_trace B 2,hg,pow_one,pow_succ _ 2,sq,
    mix_mul h,mix_mul h,tr_mix,tr_mix,tr_mix]
  norm_num

theorem block_support : supp5 (W5 B) := by
  have up := congrArg (fun X => X * (B * Bᵀ)) (gram_relation B h hg)
  simp only [Matrix.add_mul,Matrix.smul_mul,← pow_succ] at up
  have down := congrArg (fun X => Bᵀ * X * B) (gram_relation B h hg)
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul] at down
  have d : (Bᵀ * B)^5 + (3199744:ℝ) • (Bᵀ * B)^3 =
      (6320:ℝ) • (Bᵀ * B)^4 + (332697600:ℝ) • (Bᵀ * B)^2 := by
    rw [shift B Bᵀ 4,shift B Bᵀ 2,shift B Bᵀ 3,shift B Bᵀ 1,pow_one]
    exact down
  have even (n : ℕ) : (W5 B)^(2*n) = fromBlocks ((B * Bᵀ)^n) 0 0 ((Bᵀ * B)^n) := by
    induction n with
    | zero => simp [Matrix.fromBlocks_one]
    | succ n ih =>
      rw [Nat.mul_succ,pow_add,ih,pow_succ (B * Bᵀ) n,pow_succ (Bᵀ * B) n]
      simp only [W5,sq,fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add]
  unfold supp5
  rw [even 5,even 3,even 4,even 2]
  ext i j
  cases i <;> cases j <;> simp [Matrix.smul_apply]
  · rename_i i j
    simpa only [sq,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] using
      congrFun (congrFun up i) j
  · rename_i i j
    simpa only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] using
      congrFun (congrFun d i) j
end
end Task5
