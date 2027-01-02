import Moments5
namespace Task5
open Matrix
noncomputable section

private theorem interpolate (x : ℝ)
    (h : x^10 + (3199744:ℝ)*x^6 = 6320*x^8+332697600*x^4) :
    410910720 * |x| = 9*x^6 - 58400*x^4 + 42465536*x^2 := by
  have eq : x^4*(x-76)*(x+76)*(x-20)*(x+20)*(x-12)*(x+12) = 0 := by
    linarith only [h]
  simp only [mul_eq_zero,pow_eq_zero_iff (by decide : (4:ℕ) ≠ 0),sub_eq_zero,add_eq_zero_iff_eq_neg] at eq
  rcases eq with (((((h|h)|h)|h)|h)|h)|h <;> rw [h] <;> norm_num

theorem sum_energy {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (h : A.IsHermitian) (hs : supp5 A)
    (ht : (A^2).trace = 37888) (hf : (A^4).trace = 71950336)
    (hh : (A^6).trace = 386725838848) :
    (∑ i, |h.eigenvalues i|) = 2160 := by
  let φ := Unitary.conjStarAlgAut ℝ _ h.eigenvectorUnitary
  have he : A = φ (diagonal h.eigenvalues) := h.spectral_theorem
  have htr (r : ℕ) : (A^r).trace = ∑ i, h.eigenvalues i ^ r := by
    conv_lhs => rw [he, ← map_pow, Matrix.diagonal_pow]
    change (Unitary.conjStarAlgAut ℝ _ h.eigenvectorUnitary _).trace = _
    rw [Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,
      Matrix.one_mul,Matrix.trace_diagonal]
    rfl
  have hd : supp5 (diagonal h.eigenvalues) := by
    unfold supp5
    apply φ.toAlgEquiv.injective
    rw [map_add,map_add,map_smul,map_smul,map_smul,map_pow,map_pow,map_pow,map_pow,
      show φ.toAlgEquiv (diagonal h.eigenvalues) = A from he.symm]
    exact hs
  have point (i : n) : 410910720 * |h.eigenvalues i| =
      9*h.eigenvalues i ^ 6 - 58400*h.eigenvalues i ^ 4 + 42465536*h.eigenvalues i ^ 2 := by
    apply interpolate
    unfold supp5 at hd
    simp only [Matrix.diagonal_pow,← Matrix.diagonal_smul,Matrix.diagonal_add] at hd
    exact congrFun (Matrix.diagonal_injective hd) i
  have hall := Finset.sum_congr (show (Finset.univ : Finset n) = Finset.univ from rfl)
    (fun i _ => point i)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, ← htr 2, ← htr 4, ← htr 6, ht, hf, hh] at hall
  linarith only [hall]

theorem energy5 (B : Rect) (hc : Counts) (hg : B * Bᵀ = mix 15 25 (9/2))
    (hs : (W5 B).IsHermitian) : ∑ i, |hs.eigenvalues i| = 2160 := by
  obtain ⟨h2,h4,h6⟩ := moments5 B hc hg
  exact sum_energy hs (block_support B hc hg) h2 h4 h6

#print axioms energy5
end
end Task5

