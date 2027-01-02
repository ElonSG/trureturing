import WeightedRoots
import MaxMatch
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic.NormNum

open Polynomial Matrix
namespace WeightedPath
noncomputable section

def reduced (w : ℕ → ℕ) (start : ℕ) : ℕ → ℤ[X]
  | 0 => 1
  | 1 => 1
  | k+2 =>
     (if k % 2 = 0 then X else 1) * reduced w (start + 1) (k+1)
       - C (w start : ℤ) * reduced w (start + 2) k

theorem reduced_monic (w : ℕ → ℕ) (k i : ℕ) :
    (reduced w i k).Monic ∧ (reduced w i k).natDegree = k/2 := by
  induction k using Nat.strong_induction_on generalizing i with
  | h k ih =>
    obtain _ | _ | k := k
    · simp [reduced]
    · simp [reduced]
    have h := ih (k+1) (by omega) (i+1)
    have d := ih k (by omega) (i+2)
    have hL : (if k % 2 = 0 then X else (1:ℤ[X])).Monic := by
      split <;> simp
    have hl : ((if k % 2 = 0 then X else (1:ℤ[X])) * reduced w (i+1) (k+1)).natDegree =
        (k+2)/2 := by
      rw [natDegree_mul hL.ne_zero h.1.ne_zero,h.2]
      split <;> simp only [natDegree_X,natDegree_one] <;> omega
    have hr := (natDegree_C_mul_le (w i : ℤ) (reduced w (i+2) k)).trans_eq d.2
    rw [reduced]
    have hlt := lt_of_le_of_lt hr (show k/2 <
        ((if k%2=0 then X else (1:ℤ[X])) * reduced w (i+1) (k+1)).natDegree by rw [hl]; omega)
    exact ⟨(hL.mul h.1).sub_of_left (degree_lt_degree hlt),
        (natDegree_sub_eq_left_of_natDegree_lt hlt).trans hl⟩

theorem abs_reduced (w : ℕ → ℕ) (k i : ℕ) :
    (reduced w i k).coeff 0 = (-1:ℤ)^(k/2)*(tower w i k : ℤ) := by
  induction k using Nat.strong_induction_on generalizing i with
  | h k ih =>
    obtain _ | _ | k := k
    · simp [reduced,tower]
    · simp [reduced,tower]
    rw [reduced,tower,coeff_sub,mul_coeff_zero,mul_coeff_zero,ih (k+1) (by omega),
      ih k (by omega),coeff_C_zero,show (k+2)/2 = k/2+1 by omega, pow_succ]
    split
    · simp
      ring
    · rw [show (k+1)/2 = k/2 + 1 by omega,pow_succ]
      simp
      ring


def ZJac (w : ℕ → ℕ) (i n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  band n 0 (fun k => w (i+k)) (fun _ => 1)

theorem integer_band (w : ℕ → ℕ) (i n : ℕ) :
    (ZJac w i n).charmatrix = band n X (fun k => -C (w (i+k) : ℤ)) (fun _ => -1) := by
  ext a b
  by_cases h : a=b
  · subst b
    simp [ZJac,band,charmatrix_apply_eq]
  rw [charmatrix_apply_ne _ _ _ h]
  simp only [ZJac,band,of_apply]
  split_ifs <;> simp_all

theorem recursive_char (w : ℕ → ℕ) (i k : ℕ) :
    (ZJac w i (k+2)).charpoly =
      X * (ZJac w (i+1) (k+1)).charpoly - C (w i : ℤ) * (ZJac w (i+2) k).charpoly := by
  simp only [Matrix.charpoly,integer_band]
  rw [band_step]
  simp only [Nat.add_zero,Function.comp_def, Nat.succ_eq_add_one,
    neg_mul_neg,mul_one]
  congr 2
  · congr 2
    funext j
    rw [show i + (j+1) = i+1+j by omega]
  · congr 2
    funext j
    rw [show i + (j+2) = i+2+j by omega]

theorem parity_char (w : ℕ → ℕ) (i n : ℕ) :
    (ZJac w i n).charpoly = X^(n%2) * (reduced w i n).comp (X^2) := by
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    obtain _ | _ | n := n
    · simp [Matrix.charpoly, reduced]
    · rw [Matrix.charpoly,integer_band,det_fin_one]
      simp [band,reduced]
    rw [recursive_char, ih (n+1) (by omega), ih n (by omega),reduced,sub_comp,mul_comp,
      mul_comp,C_comp]
    by_cases h : n%2=0
    · rw [show (n+1)%2 = 1 by omega,show (n+2)%2=0 by omega,
        ite_eq_left h, X_comp,h]
      ring
    · rw [show (n+1)%2 = 0 by omega,show (n+2)%2=1 by omega,
        ite_eq_right h,one_comp,show n%2=1 by omega]
      ring

end
end WeightedPath
