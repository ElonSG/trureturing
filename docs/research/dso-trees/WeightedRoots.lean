import Jacobi
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Trace

open Matrix Polynomial
namespace WeightedPath
noncomputable section

def weight (n i : ℕ) : ℝ := if i=0 ∨ i+2=n then Real.sqrt 10 else 3

def weightSquare (n i : ℕ) : ℤ := if i=0 ∨ i+2=n then 10 else 9

theorem weight_sq (n i : ℕ) : weight n i ^ 2 = (weightSquare n i : ℝ) := by
  simp only [weight,weightSquare]
  split <;> norm_num

def realBand (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := band n 0 (weight n) (weight n)
def intBand (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := band n 0 (weightSquare n) (fun _ => 1)

theorem real_hermitian (n : ℕ) : (realBand n).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  ext i j
  simp only [transpose_apply,realBand,band,of_apply]
  by_cases h : i = j
  · subst j
    simp
  by_cases h₁ : i.val+1=j.val <;> by_cases h₂ : j.val+1=i.val <;>
    simp [h,Ne.symm h,h₁,h₂]; omega

theorem char_band (n : ℕ) (u l : ℕ → ℝ) :
    (band n 0 u l).charmatrix = band n X (fun i => -C (u i)) (fun i => -C (l i)) := by
  ext i j
  by_cases h : i=j
  · subst j
    simp [band,charmatrix_apply_eq]
  rw [charmatrix_apply_ne _ _ _ h]
  simp only [band,of_apply]
  split_ifs <;> simp_all
theorem charpoly_integral (n : ℕ) :
    (realBand n).charpoly = (intBand n).charpoly.map (algebraMap ℤ ℝ) := by
  rw [← Matrix.charpoly_map]
  have he : (intBand n).map (algebraMap ℤ ℝ) =
      band n 0 (fun i => (weightSquare n i : ℝ)) (fun _ => 1) := by
    ext i j
    simp only [intBand,band,map_apply,of_apply]
    split_ifs <;> simp
  rw [he]
  unfold Matrix.charpoly realBand
  rw [char_band,char_band]
  apply band_det_eq
  intro i _
  rw [neg_mul_neg,neg_mul_neg,map_one,mul_one,← map_mul,← sq,weight_sq]

theorem eigen_integral (n : ℕ) (i : Fin n) :
    IsIntegral ℤ ((real_hermitian n).eigenvalues i) := by
  refine ⟨(intBand n).charpoly, Matrix.charpoly_monic _,?_⟩
  rw [← Polynomial.eval_map]
  rw [← charpoly_integral, (real_hermitian n).charpoly_eq, Polynomial.eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp

end
end WeightedPath
