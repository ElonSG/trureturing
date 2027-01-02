import Small45
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation
namespace Small45
open Matrix
noncomputable section
set_option autoImplicit false

def core (x y : ℝ) : Matrix Hub Hub ℝ :=
  fun i j => (if i.1 = j.1 then x else 0) + y

theorem gram : B * Bᵀ = core (25/9) (5/3) := by
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_sum_type,Fintype.sum_prod_type]
  let a := Real.sqrt 5 / 3
  have h (u v k : Fin 5) : (if u=k then 0 else a)*(if v=k then 0 else a) =
      a^2 - (if u=k then a^2 else 0) - (if v=k then a^2 else 0) +
        (if u=k then a else 0) * (if v=k then a else 0) := by
    split_ifs <;> ring
  change (∑ k : Fin 5, ∑ _t : Fin 4, (if i.1=k then a else 0)*(if j.1=k then a else 0)) +
    (∑ k : Fin 5,(if i.1=k then 0 else a)*(if j.1=k then 0 else a)) = _
  simp only [h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,ite_mul,zero_mul]
  simp [a,← sq,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  split
  · next he => norm_num [core,he]
  · next he => norm_num [core,Ne.symm he]
theorem core_mul (a b c d : ℝ) :
    core a b * core c d = core (4*a*c) (4*(a*d+b*c)+20*b*d) := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [core,add_mul,mul_add,Finset.sum_add_distrib,ite_mul,mul_ite,
    zero_mul,mul_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  by_cases h : i.1 = j.1
  · simp [h]
    ring
  · simp [h]
    ring


def W : Matrix Node Node ℝ := fromBlocks 0 B Bᵀ 0

theorem trace_core (a b : ℝ) : (core a b).trace = 20*(a+b) := by
  simp [trace,core,diag_apply,Hub]
  ring

theorem trace_blocks (A : Matrix Hub Hub ℝ) (D : Matrix Tip Tip ℝ) :
    (fromBlocks A (0 : Matrix Hub Tip ℝ) (0 : Matrix Tip Hub ℝ) D).trace =
      A.trace + D.trace := by
  simp [trace, Fintype.sum_sum_type]

theorem trace_two : (W^2).trace = 1600/9 := by
  simp only [W,sq,fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,
    trace_blocks,Matrix.trace_mul_comm Bᵀ B,gram,trace_core]
  norm_num

theorem trace_four : (W^4).trace = 400000/81 := by
  have swap : (Bᵀ * B * (Bᵀ * B)).trace = (B * Bᵀ * (B * Bᵀ)).trace := by
    rw [← Matrix.mul_assoc,Matrix.trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  rw [pow_add W 2 2]
  simp only [W,sq,fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,
    trace_blocks,swap,gram,core_mul,trace_core]
  norm_num


theorem core_relation :
    (B * Bᵀ)^3 + (40000/81 : ℝ) • (B * Bᵀ) = (500/9 : ℝ) • (B * Bᵀ)^2 := by
  rw [gram,pow_succ,sq,core_mul,core_mul]
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,core]
  split
  · next he => norm_num [core,he]
  · next he => norm_num [core,Ne.symm he]

def relation {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) : Prop :=
  A^8 + (40000/81 : ℝ) • A^4 = (500/9 : ℝ) • A^6

private theorem shift {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (X : Matrix ι κ ℝ) (Y : Matrix κ ι ℝ) (n : ℕ) :
    (Y*X)^(n+1) = Y * (X*Y)^n * X := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih,pow_succ]
    simp only [Matrix.mul_assoc]

theorem relW : relation W := by
  have up := congrArg (fun X => X * (B * Bᵀ)) core_relation
  simp only [Matrix.add_mul,Matrix.smul_mul,← pow_succ] at up
  have down := congrArg (fun X => Bᵀ * X * B) core_relation
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul] at down
  have d : (Bᵀ * B)^4 + (40000/81 : ℝ) • (Bᵀ * B)^2 = (500/9 : ℝ) • (Bᵀ * B)^3 := by
    rw [shift B Bᵀ 3, shift B Bᵀ 1, shift B Bᵀ 2, pow_one]
    exact down
  have even (n : ℕ) : W^(2*n) = fromBlocks ((B * Bᵀ)^n) 0 0 ((Bᵀ * B)^n) := by
    induction n with
    | zero => simp [Matrix.fromBlocks_one]
    | succ n ih =>
      rw [Nat.mul_succ,pow_add,ih,pow_succ (B * Bᵀ) n,pow_succ (Bᵀ * B) n]
      simp only [W,sq,fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add]
  unfold relation
  rw [even 4,even 2,even 3]
  ext i j
  cases i <;> cases j <;> simp [Matrix.smul_apply]
  · have eq : (B * Bᵀ)^4 + (40000/81 : ℝ) • (B * Bᵀ)^2 = (500/9 : ℝ) • (B * Bᵀ)^3 := by simpa only [sq] using up
    rename_i i j
    simpa only [Matrix.add_apply, Matrix.smul_apply,smul_eq_mul] using congrFun (congrFun eq i) j
  · rename_i i j
    simpa only [Matrix.add_apply, Matrix.smul_apply,smul_eq_mul] using congrFun (congrFun d i) j


private theorem abs_formula (x : ℝ)
    (h : x^8 + 40000/81*x^4 = 500/9*x^6) :
    6000 * |x| = 2100*x^2 - 27*x^4 := by
  have eq : x^4 * (x-10/3) * (x+10/3) * (x-20/3) * (x+20/3) = 0 := by
    linarith only [h]
  simp only [mul_eq_zero,pow_eq_zero_iff (by decide : (4:ℕ) ≠ 0),sub_eq_zero,
    add_eq_zero_iff_eq_neg] at eq
  rcases eq with (((h|h)|h)|h)|h <;> rw [h] <;> norm_num


theorem energy_via_moments {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (h : A.IsHermitian)
    (hr : relation A) (ht : (A^2).trace = 1600/9) (hf : (A^4).trace = 400000/81) :
    ∑ i, |h.eigenvalues i| = 40 := by
  let U := h.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℝ _ U
  have he : A = φ (diagonal h.eigenvalues) := h.spectral_theorem
  have htr (r : ℕ) : (A^r).trace = ∑ i, h.eigenvalues i ^ r := by
    conv_lhs => rw [he, ← map_pow, Matrix.diagonal_pow]
    change (Unitary.conjStarAlgAut ℝ _ U _).trace = _
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
      Unitary.coe_star_mul_self,Matrix.one_mul,Matrix.trace_diagonal]
    rfl
  have hd : relation (diagonal h.eigenvalues) := by
    unfold relation
    apply φ.toAlgEquiv.injective
    rw [map_add,map_smul,map_smul,map_pow,map_pow,map_pow,show φ.toAlgEquiv (diagonal h.eigenvalues) = A from he.symm]
    exact hr
  have point (i : Fin n) : 6000 * |h.eigenvalues i| =
      2100 * h.eigenvalues i ^ 2 - 27 * h.eigenvalues i ^ 4 := by
    apply abs_formula
    unfold relation at hd
    simp only [Matrix.diagonal_pow,← Matrix.diagonal_smul,Matrix.diagonal_add] at hd
    exact congrFun (Matrix.diagonal_injective hd) i
  have hall := Finset.sum_congr (show (Finset.univ : Finset (Fin n)) = Finset.univ from rfl) (fun i _ => point i)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,
    ← htr 2,← htr 4,ht,hf] at hall
  linarith only [hall]

theorem energy_reindex {A : Matrix (Fin 45) (Fin 45) ℝ}
    (h : A.IsHermitian) (e : Fin 45 ≃ Node) (hw : A.submatrix e.symm e.symm = W) :
    ∑ i, |h.eigenvalues i| = 40 := by
  let φ := Matrix.reindexAlgEquiv ℝ ℝ e
  have hw' : φ A = W := hw
  have ht (r : ℕ) : (A^r).trace = (W^r).trace := by
    rw [← hw', ← map_pow]
    apply Fintype.sum_equiv e
    intro i
    simp [φ,coe_reindexAlgEquiv,reindex_apply]
  apply energy_via_moments h _ ((ht 2).trans trace_two) ((ht 4).trans trace_four)
  unfold relation
  apply φ.injective
  rw [map_add,map_smul,map_smul,map_pow,map_pow,map_pow,hw']
  exact relW

#print axioms energy_reindex
end
end Small45
end D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation

namespace D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation.Small45

theorem energy_45 : diminishedSomborEnergy G45 = 40 := by
  have h : (diminishedSomborMatrix G45).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    simp only [Matrix.transpose_apply,diminishedSomborMatrix,G45.adj_comm,add_comm]
  exact energy_reindex h e45 entries

theorem task_two_upper_bound :
    ∃ G : SimpleGraph (Fin 45), ∃ _ : DecidableRel G.Adj, G.Connected ∧
      (∃ i j, G.Adj i j) ∧ diminishedSomborEnergy G = (↑(40 : ℤ) : ℝ) := by
  refine ⟨G45, inferInstance, connected, has_edge, ?_⟩
  exact_mod_cast energy_45

#print axioms task_two_upper_bound
end D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation.Small45
