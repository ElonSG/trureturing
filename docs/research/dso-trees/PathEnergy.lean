import TraceBand
import PathWeights
import OddPathSpectrum

open Matrix Polynomial SimpleGraph
open D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation

namespace WeightedPath
noncomputable section

theorem path_is_band {n : ℕ} (hn : 3 ≤ n) :
    realBand n = (3 * Real.sqrt 2) • diminishedSomborMatrix (pathGraph n) := by
  rw [PathWeights.scaled_path hn]
  ext i j
  simp only [realBand,band,Matrix.of_apply]
  split
  · rename_i he
    subst j
    simp
  · rfl

theorem char_smul_real {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h : A.IsHermitian) (r : ℝ) :
    (r • A).charpoly = ∏ i, (X - C (r * h.eigenvalues i)) := by
  conv_lhs =>
    rw [h.spectral_theorem,← map_smul,Unitary.conjStarAlgAut_apply,
      Matrix.charpoly_mul_comm,← Matrix.mul_assoc]
  simp [← Matrix.diagonal_smul, Matrix.charpoly_diagonal]

theorem energy_scale {n : ℕ} (hn : 3 ≤ n) :
    (∑ i, |(real_hermitian n).eigenvalues i|) =
      (3*Real.sqrt 2) * diminishedSomborEnergy (pathGraph n) := by
  let G := pathGraph n
  have hs : (diminishedSomborMatrix G).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    simp only [Matrix.transpose_apply,diminishedSomborMatrix,G.adj_comm,add_comm]
  let r := (3:ℝ) * Real.sqrt 2
  have he : (realBand n).charpoly = ∏ i, (X - C (r * hs.eigenvalues i)) := by
    rw [path_is_band hn]
    exact char_smul_real hs _
  rw [(real_hermitian n).charpoly_eq] at he
  have hr := congrArg Polynomial.roots he
  have hprod (f : Fin n → ℝ) :
      (∏ i, (X - C (f i))).roots = (Finset.univ : Finset (Fin n)).val.map f := by
    rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _)]
    simp
  rw [hprod,hprod] at hr
  have ha := congrArg (fun S : Multiset ℝ => (S.map abs).sum) hr
  simp only [Multiset.map_map,Function.comp_def] at ha
  change (∑ i, |(real_hermitian n).eigenvalues i|) = (∑ i, |r * hs.eigenvalues i|) at ha
  rw [ha]
  simp only [abs_mul,abs_of_nonneg (by unfold r; positivity : 0 ≤ r),← Finset.mul_sum]
  rfl

theorem roots_integral {n m : ℕ} {s : Fin m → ℝ}
    (h : (reduced (edges n) 0 n).map (algebraMap ℤ ℝ) = ∏ i, (X - C (s i^2))) (i : Fin m) :
    IsIntegral ℤ (s i) := by
  refine ⟨(reduced (edges n) 0 n).comp (X^2),
    (reduced_monic _ _ _).1.comp (monic_X_pow _) (by simp),?_⟩
  rw [← Polynomial.eval_map,Polynomial.map_comp,Polynomial.map_pow,map_X,
    Polynomial.eval_comp,Polynomial.eval_pow,Polynomial.eval_X,h,Polynomial.eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp

theorem at_least_four {n : ℕ} (hn : 4 ≤ n) :
    Irrational (diminishedSomborEnergy (pathGraph n)) := by
  obtain ⟨d,s,hs,hf,ha,hprod,hsum⟩ := splitTrace hn
  have hei : 2*∑ i,s i = 3 * Real.sqrt 2 * diminishedSomborEnergy (pathGraph n) :=
    ha.trans (energy_scale (by omega))
  have heq : (2*∑ i,s i)/(3*Real.sqrt 2) = diminishedSomborEnergy (pathGraph n) := by
    rw [hei,mul_comm]
    exact mul_div_cancel_right₀ _ (by positivity)
  rw [← heq]
  rcases Nat.even_or_odd n with ⟨m,hm⟩ | ⟨m,hm⟩
  · apply PathSpectrum.odd_square_sum s (roots_integral hf)
    refine ⟨9*m-4,?_⟩
    have hb : 4 ≤ 9*m := by omega
    rw [hsum, Nat.cast_sub hb,hm]
    push_cast
    ring
  · apply PathSpectrum.odd_square_product s hs ⟨_,(reduced_monic _ _ _).1,hf⟩
    refine ⟨m,?_⟩
    rw [hprod,hm, odd0 m (by omega)]

#print axioms at_least_four
end
end WeightedPath
