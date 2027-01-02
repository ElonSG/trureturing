import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace WeightedPath
open Polynomial Matrix


private theorem positive_factorization (q : ℝ[X]) (hm : q.Monic) (hz : q.coeff 0 ≠ 0)
    (hf : (q.comp (X^2)).Splits) :
    ∃ (m : ℕ) (s : Fin m → ℝ), (∀ i, 0 < s i) ∧ q = ∏ i, (X - C (s i^2)) := by
  have hs : (q.comp (X^2)).Monic := hm.comp (monic_X.pow 2) (by simp)
  induction hdeg : q.natDegree using Nat.strong_induction_on generalizing q with
  | h d ih =>
    by_cases h : q.natDegree = 0
    · refine ⟨0,fun _ => 0, by simp,?_⟩
      have he := eq_C_of_natDegree_eq_zero h
      rw [show q.coeff 0 = 1 by simpa [leadingCoeff,h] using hm.leadingCoeff] at he
      simpa using he
    have hd : (q.comp (X^2)).degree ≠ 0 := by
      intro hh
      have hn := natDegree_eq_of_degree_eq_some hh
      rw [Polynomial.natDegree_comp] at hn
      simp only [natDegree_X_pow] at hn
      change q.natDegree * 2 = 0 at hn
      omega
    obtain ⟨r,hr⟩ := hf.exists_eval_eq_zero hd
    rw [Polynomial.eval_comp,Polynomial.eval_pow,Polynomial.eval_X] at hr
    have hr0 : r ≠ 0 := by
      intro e
      subst r
      simp only [zero_pow (by decide : (2:ℕ)≠0),← Polynomial.coeff_zero_eq_eval_zero] at hr
      exact hz hr
    obtain ⟨p,hp⟩ := Polynomial.dvd_iff_isRoot.mpr (show q.IsRoot (r^2) from hr)
    have hpmon := (monic_X_sub_C (r^2)).of_mul_monic_left (hp ▸ hm)
    have hp0 : p.coeff 0 ≠ 0 := by
      rw [hp,coeff_zero_eq_eval_zero,eval_mul,← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero] at hz
      exact right_ne_zero_of_mul hz
    have hps : (p.comp (X^2)).Splits := by
      refine hf.of_dvd hs.ne_zero ?_
      rw [hp,mul_comp]
      exact dvd_mul_left _ _
    have hlt : p.natDegree < q.natDegree := by
      rw [hp,natDegree_mul (X_sub_C_ne_zero _) hpmon.ne_zero,natDegree_X_sub_C]
      omega
    obtain ⟨m,s,hpos,he⟩ := ih p.natDegree (by omega) p hpmon hp0 hps (hpmon.comp (monic_X.pow 2) (by simp)) rfl
    refine ⟨m+1,Fin.cons |r| s,?_,?_⟩
    · intro i
      cases i using Fin.cases
      · exact abs_pos.mpr hr0
      · exact hpos _
    · rw [hp,he,Fin.prod_univ_succ]
      simp


theorem moments {m n ε : ℕ} (f : ℝ → ℝ) (hf : f 0 = 0) (hn : ∀ r, f (-r) = f r)
    (a : Fin n → ℝ) (s : Fin m → ℝ) (ht : (∏ i, (X-C (a i))) =
        X^ε * ∏ i, ((X-C (s i))*(X-C (-s i)))) :
    2 * (∑ i, f (s i)) = ∑ i, f (a i) := by
  let l (x : ℝ) := (X - C x)
  have hl (x : ℝ) : l x ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have hp : ∏ i, l (a i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => hl _)
  have he : ∏ i, (l (s i)*l (-s i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ _ => mul_ne_zero (hl _) (hl _))
  change (∏ i, l (a i)) = X^ε * ∏ i, (l (s i)*l (-s i)) at ht
  have hr := congrArg Polynomial.roots ht
  rw [Polynomial.roots_prod _ _ hp,Polynomial.roots_mul ((ht ▸ hp) : _),
    Polynomial.roots_X_pow,Polynomial.roots_prod _ _ he] at hr
  have heq (x : ℝ) : (l x * l (-x)).roots = {x} + {-x} := by
    rw [Polynomial.roots_mul (mul_ne_zero (hl _) (hl _))]
    simp [l]
  have hs := congrArg (fun r : Multiset ℝ => (r.map f).sum) hr
  simp only [heq] at hs
  simp [l,Function.comp_def] at hs
  rw [Multiset.map_nsmul,Multiset.sum_nsmul] at hs
  simpa [hf,hn,two_mul, Fin.sum_ofFn] using hs.symm


private theorem trace_square {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (h : A.IsHermitian) :
    (A^2).trace = ∑ i, (h.eigenvalues i)^2 := by
  let U := h.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℝ _ U
  have he : A = φ (diagonal h.eigenvalues) := h.spectral_theorem
  conv_lhs => rw [he,← map_pow,Matrix.diagonal_pow]
  change (Unitary.conjStarAlgAut ℝ _ U _).trace = _
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
      Unitary.coe_star_mul_self,Matrix.one_mul,Matrix.trace_diagonal]
  rfl

theorem decompose {n ε : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h : A.IsHermitian) (P : ℤ[X]) (hm : P.Monic)
    (hz : P.coeff 0 ≠ 0)
    (hf : A.charpoly = X^ε * (P.map (algebraMap ℤ ℝ)).comp (X^2)) :
    ∃ (m : ℕ) (s : Fin m → ℝ), (∀ i, 0 < s i) ∧
      (P.map (algebraMap ℤ ℝ) = ∏ i, (X - C (s i^2))) ∧
      (2 * ∑ i, s i = ∑ i, |h.eigenvalues i|) ∧
      (∏ i, s i^2) = |(P.coeff 0:ℝ)| ∧
      2 * (∑ i,s i^2) = (A^2).trace := by
  let q := P.map (algebraMap ℤ ℝ)
  have hq : q.Monic := hm.map _
  have hz' : q.coeff 0 ≠ 0 := by simpa [q,Polynomial.coeff_map] using hz
  have hsp : A.charpoly.Splits := by
    rw [h.charpoly_eq]
    exact Polynomial.Splits.prod (fun _ _ => Polynomial.Splits.X_sub_C _)
  obtain ⟨m,s,hpos,hprod⟩ := positive_factorization q hq hz'
    (hsp.of_dvd A.charpoly_monic.ne_zero (by rw [hf]; exact dvd_mul_left _ _))
  have hchar : (∏ i, (X-C (h.eigenvalues i))) =
      X^ε * ∏ i, ((X-C (s i))*(X-C (-s i))) := by
    have hmap := hf
    change A.charpoly = X^ε * q.comp (X^2) at hmap
    rw [hprod,Polynomial.prod_comp] at hmap
    have had (i : Fin m) : (X-C (s i^2)).comp (X^2) = (X-C (s i))*(X-C (-s i)) := by
      rw [Polynomial.sub_comp,X_comp,C_comp,map_neg,map_pow]
      ring
    simp_rw [had] at hmap
    simpa using h.charpoly_eq.symm.trans hmap
  refine ⟨m,s,hpos,hprod,?_,?_,?_⟩
  · have hh := moments abs (by simp) abs_neg h.eigenvalues s hchar
    simpa only [fun i => abs_of_pos (hpos i)] using hh
  · have hcv : (P.coeff 0:ℝ) = q.coeff 0 := by simp [q,coeff_map]
    rw [hcv,hprod,coeff_zero_eq_eval_zero,Polynomial.eval_prod]
    simp only [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,zero_sub]
    have hm' : ∀ f : Fin m → ℝ, |∏ i, f i| = ∏ i, |f i| := by
      intro f
      exact map_prod (absHom : ℝ →*₀ ℝ) _ _
    rw [hm']
    simp
  · rw [trace_square h]
    exact moments (fun x => x^2) (by norm_num) (by simp) h.eigenvalues s hchar

#print axioms decompose
end WeightedPath
