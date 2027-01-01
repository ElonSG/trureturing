import Counterexample

namespace D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation
open Matrix

/-- Spectral support, using only the matrix polynomial. -/
theorem half_integral (h : (diminishedSomborMatrix G135).IsHermitian)
    (i : Fin 135) :
    let x := h.eigenvalues i
    x = 0 ∨ x = 15/2 ∨ x = -(15/2) ∨ x = 55/2 ∨ x = -(55/2) := by
  let φ := Matrix.reindexAlgEquiv ℝ ℝ e135
  let ψ := (Unitary.conjStarAlgAut ℝ _ h.eigenvectorUnitary).toAlgEquiv.trans φ
  have hw : ψ (diagonal h.eigenvalues) = W := by
    change φ ((Unitary.conjStarAlgAut ℝ _ h.eigenvectorUnitary) (diagonal h.eigenvalues)) = W
    have he : diminishedSomborMatrix G135 =
        (Unitary.conjStarAlgAut ℝ _ h.eigenvectorUnitary) (diagonal h.eigenvalues) :=
      h.spectral_theorem
    rw [← he]
    exact entries
  have hd : relation (diagonal h.eigenvalues) := by
    unfold relation
    apply ψ.injective
    rw [map_add,map_smul,map_smul,map_pow,map_pow,map_pow,hw]
    exact relW
  unfold relation at hd
  simp only [Matrix.diagonal_pow,← Matrix.diagonal_smul,Matrix.diagonal_add] at hd
  have hroot : h.eigenvalues i ^ 8 + 680625/16 * h.eigenvalues i ^ 4 =
      1625/2 * h.eigenvalues i ^ 6 := congrFun (Matrix.diagonal_injective hd) i
  let x := h.eigenvalues i
  have eq : x^4 * (x-15/2) * (x+15/2) * (x-55/2) * (x+55/2) = 0 := by
    unfold x
    linarith only [hroot]
  simp only [mul_eq_zero,pow_eq_zero_iff (by decide : (4:ℕ) ≠ 0),sub_eq_zero,
    add_eq_zero_iff_eq_neg] at eq
  simp only [← or_assoc]
  exact eq
#print axioms half_integral
end D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation
