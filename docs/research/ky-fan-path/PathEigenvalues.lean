import Mathlib

open scoped BigOperators Matrix
open Finset Real

namespace KyFanPath

noncomputable def pathAngle {n : ℕ} (j : Fin n) : ℝ :=
  ((j : ℕ) + 1 : ℝ) * π / ((n : ℝ) + 1)

noncomputable def pathValue {n : ℕ} (j : Fin n) : ℝ :=
  2 * cos (pathAngle j)

noncomputable def pathWave {n : ℕ} (j : Fin n) (i : Fin n) : ℝ :=
  sin (((i : ℕ) + 1 : ℝ) * pathAngle j)

theorem pathAngle_bounds {n : ℕ} (j : Fin n) :
    0 < pathAngle j ∧ pathAngle j < π := by
  have hj : ((j : ℕ) : ℝ) < n := by exact_mod_cast j.isLt
  unfold pathAngle
  refine ⟨by positivity, (div_lt_iff₀ (by positivity)).2 ?_⟩
  rw [mul_comm π]
  exact (mul_lt_mul_of_pos_right (by linarith : ((j : ℕ) : ℝ) + 1 < (n : ℝ) + 1) pi_pos)

theorem pathValue_strictAnti {n : ℕ} : StrictAnti (@pathValue n) := by
  intro i j hij
  have h : pathAngle i < pathAngle j := by
    have h' : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast hij
    unfold pathAngle
    gcongr
  have ci := pathAngle_bounds i
  have cj := pathAngle_bounds j
  unfold pathValue
  exact mul_lt_mul_of_pos_left (strictAntiOn_cos ⟨ci.1.le, ci.2.le⟩ ⟨cj.1.le, cj.2.le⟩ h) (by norm_num)

theorem pathWave_ne_zero {n : ℕ} (j : Fin n) : pathWave j ≠ 0 := by
  intro h
  have hj := pathAngle_bounds j
  have he := congrFun h (⟨0, Nat.zero_lt_of_lt j.isLt⟩ : Fin n)
  simp [pathWave] at he
  exact (sin_pos_of_pos_of_lt_pi hj.1 hj.2).ne' he

private theorem sum_before {n : ℕ} (i : Fin n) (a : ℝ) :
    (∑ v : Fin n, if (v : ℕ) + 1 = (i : ℕ) then sin (((v : ℕ) + 1 : ℝ) * a) else 0) =
      sin (((i : ℕ) : ℝ) * a) := by
  by_cases hi : (i : ℕ) = 0
  · simp [hi]
  · let u : Fin n := ⟨(i : ℕ) - 1, by omega⟩
    have hu : (u : ℕ) + 1 = (i : ℕ) := by change (i : ℕ) - 1 + 1 = _; omega
    have pick (v : Fin n) : (v : ℕ) + 1 = (i : ℕ) ↔ v = u := by
      constructor
      · intro h
        apply Fin.ext
        omega
      · rintro rfl
        exact hu
    simp_rw [pick]
    rw [Finset.sum_ite_eq']
    simp only [mem_univ, ite_true]
    exact congrArg (fun x : ℝ => sin (x * a)) (by exact_mod_cast hu)

private theorem sum_after {n : ℕ} (i j : Fin n) :
    (∑ v : Fin n, if (i : ℕ) + 1 = (v : ℕ) then pathWave j v else 0) =
      sin (((i : ℕ) + 2 : ℝ) * pathAngle j) := by
  by_cases hi : (i : ℕ) + 1 < n
  · let u : Fin n := ⟨(i : ℕ) + 1, hi⟩
    have pick (v : Fin n) : (i : ℕ) + 1 = (v : ℕ) ↔ v = u := by
      rw [Fin.ext_iff]
      exact eq_comm
    simp_rw [pick]
    rw [Finset.sum_ite_eq']
    simp only [mem_univ, ite_true, pathWave, u, Nat.cast_add, Nat.cast_one]
    ring_nf
  · have he : (i : ℕ) + 1 = n := by omega
    have hnone (v : Fin n) : ¬ (i : ℕ) + 1 = (v : ℕ) := by omega
    have he' : ((i : ℕ) + 2 : ℝ) = (n : ℝ) + 1 := by
      have h : ((i : ℕ) : ℝ) + 1 = n := by exact_mod_cast he
      linarith
    rw [he', pathAngle]
    have hphase : ((n : ℝ) + 1) * (((j : ℕ) + 1 : ℝ) * π / ((n : ℝ) + 1)) =
        ((j : ℕ) + 1 : ℝ) * π := by field_simp
    rw [hphase]
    simpa [hnone] using (sin_nat_mul_pi ((j : ℕ) + 1)).symm

theorem pathWave_eigen {n : ℕ} (j : Fin n) :
    (SimpleGraph.pathGraph n).adjMatrix ℝ *ᵥ pathWave j = pathValue j • pathWave j := by
  ext i
  change (∑ v : Fin n, (SimpleGraph.pathGraph n).adjMatrix ℝ i v * pathWave j v) =
    pathValue j * pathWave j i
  have split (v : Fin n) : (SimpleGraph.pathGraph n).adjMatrix ℝ i v * pathWave j v =
      (if (v : ℕ) + 1 = (i : ℕ) then pathWave j v else 0) +
      (if (i : ℕ) + 1 = (v : ℕ) then pathWave j v else 0) := by
    by_cases hp : (v : ℕ) + 1 = (i : ℕ)
    · have hn : ¬ (i : ℕ) + 1 = (v : ℕ) := by omega
      simp [SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj, hp, hn]
    · by_cases hn : (i : ℕ) + 1 = (v : ℕ) <;>
        simp [SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj, hp, hn]
  simp_rw [split]
  rw [Finset.sum_add_distrib]
  have hb : (∑ v : Fin n, if (v : ℕ) + 1 = (i : ℕ) then pathWave j v else 0) =
      sin (((i : ℕ) : ℝ) * pathAngle j) := sum_before i (pathAngle j)
  rw [hb, sum_after, pathValue, pathWave]
  let t := (((i : ℕ) : ℝ) + 1) * pathAngle j
  have h₁ : ((i : ℕ) : ℝ) * pathAngle j = t - pathAngle j := by dsimp [t]; ring
  have h₂ : (((i : ℕ) : ℝ) + 2) * pathAngle j = t + pathAngle j := by dsimp [t]; ring
  rw [h₁, h₂, sin_sub, sin_add]
  dsimp [t]
  ring

theorem pathValue_mem_spectrum {n : ℕ} (j : Fin n) :
    pathValue j ∈ spectrum ℝ ((SimpleGraph.pathGraph n).adjMatrix ℝ) := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := pathWave j)
  exact ⟨Module.End.mem_eigenspace_iff.mpr (pathWave_eigen j), pathWave_ne_zero j⟩

theorem pathEigenvalues {n : ℕ}
    (h : ((SimpleGraph.pathGraph n).adjMatrix ℝ).IsHermitian) :
    ∃ e : Fin n ≃ Fin n, ∀ j, h.eigenvalues (e j) = pathValue j := by
  have hs (j : Fin n) : ∃ i, h.eigenvalues i = pathValue j := by
    have hm := pathValue_mem_spectrum j
    rw [h.spectrum_real_eq_range_eigenvalues] at hm
    exact hm
  choose f hf using hs
  have hinj : Function.Injective f := by
    intro i j he
    apply pathValue_strictAnti.injective
    rw [← hf i, ← hf j, he]
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩), hf⟩

/-- Alternate the two ends of the decreasing eigenvalue list. -/
def foldPath {n : ℕ} (i : Fin n) : Fin n :=
  if (i : ℕ) % 2 = 0 then ⟨(i : ℕ) / 2, by omega⟩
  else ⟨n - 1 - (i : ℕ) / 2, by omega⟩

theorem foldPath_bijective {n : ℕ} : Function.Bijective (@foldPath n) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, rfl⟩
  intro i j h
  have he := congrArg Fin.val h
  unfold foldPath at he
  split_ifs at he <;> simp only at he <;> apply Fin.ext <;> omega

noncomputable def foldedAngle {n : ℕ} (i : Fin n) : ℝ :=
  (((i : ℕ) / 2 : ℕ) + 1 : ℝ) * π / ((n : ℝ) + 1)

theorem foldedAngle_bounds {n : ℕ} (i : Fin n) :
    0 < foldedAngle i ∧ foldedAngle i ≤ π / 2 := by
  have hi : 2 * ((i : ℕ) / 2 + 1) ≤ n + 1 := by omega
  have h : (2 : ℝ) * (((i : ℕ) / 2 : ℕ) + 1 : ℝ) ≤ n + 1 := by exact_mod_cast hi
  unfold foldedAngle
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  nlinarith [mul_le_mul_of_nonneg_right h pi_pos.le]

theorem abs_pathValue_fold {n : ℕ} (i : Fin n) :
    |pathValue (foldPath i)| = 2 * cos (foldedAngle i) := by
  have hc : 0 ≤ cos (foldedAngle i) := by
    have h := foldedAngle_bounds i
    exact cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h.2⟩
  have ha : 0 ≤ 2 * cos (foldedAngle i) := by positivity
  unfold pathValue foldPath
  split
  · exact abs_of_nonneg ha
  · have hi : n - 1 - (i : ℕ) / 2 + ((i : ℕ) / 2 + 1) = n := by omega
    have h : ((n - 1 - (i : ℕ) / 2 : ℕ) : ℝ) + (((i : ℕ) / 2 : ℕ) + 1 : ℝ) = n := by
      exact_mod_cast hi
    have he : pathAngle (⟨n - 1 - (i : ℕ) / 2, by omega⟩ : Fin n) = π - foldedAngle i := by
      unfold pathAngle foldedAngle
      dsimp only
      field_simp
      linarith [congrArg (fun u : ℝ => u * π) h]
    rw [he, cos_pi_sub, mul_neg, abs_neg, abs_of_nonneg ha]

theorem pathSingularList {n : ℕ}
    (h : ((SimpleGraph.pathGraph n).adjMatrix ℝ).IsHermitian) :
    ∃ e : Fin n ≃ Fin n, Antitone (fun i => |h.eigenvalues (e i)|) ∧
      ∀ i, |h.eigenvalues (e i)| = 2 * cos (foldedAngle i) := by
  obtain ⟨e, he⟩ := pathEigenvalues h
  let f := (Equiv.ofBijective _ foldPath_bijective).trans e
  have hv (i : Fin n) : |h.eigenvalues (f i)| = 2 * cos (foldedAngle i) := by
    change |h.eigenvalues (e (foldPath i))| = _
    rw [he, abs_pathValue_fold]
  refine ⟨f, ?_, hv⟩
  intro i j hij
  dsimp only
  rw [hv, hv]
  have hi := foldedAngle_bounds i
  have hj := foldedAngle_bounds j
  have hle : foldedAngle i ≤ foldedAngle j := by
    unfold foldedAngle
    gcongr
    exact Fin.le_iff_val_le_val.mp hij
  exact mul_le_mul_of_nonneg_left (strictAntiOn_cos.antitoneOn
    ⟨hi.1.le, by linarith [pi_pos]⟩ ⟨hj.1.le, by linarith [pi_pos]⟩ hle) (by norm_num)

/-- The singular values of the linear map are the folded absolute eigenvalues. -/
theorem pathSingularValues {n : ℕ} (i : Fin n) :
    (Matrix.toEuclideanLin ((SimpleGraph.pathGraph n).adjMatrix ℝ)).singularValues i =
      2 * cos (foldedAngle i) := by
  let M := (SimpleGraph.pathGraph n).adjMatrix ℝ
  let A := Matrix.toEuclideanLin M
  have h : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr
    (SimpleGraph.isSymm_adjMatrix _)
  have hA : A.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr h
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  obtain ⟨e, hsort, he⟩ := pathSingularList h
  let μ : Fin n → ℝ := fun j => (h.eigenvalues (e j)) ^ 2
  have hμ : Antitone μ := by
    intro u v huv
    exact sq_le_sq.mpr (hsort huv)
  let b := h.eigenvectorBasis.reindex e.symm
  have hb (j : Fin n) : A (b j) = h.eigenvalues (e j) • b j := by
    simp only [b, OrthonormalBasis.reindex_apply, Equiv.symm_symm]
    apply WithLp.ofLp_injective
    exact h.mulVec_eigenvectorBasis (e j)
  let Q := LinearMap.adjoint A ∘ₗ A
  have hQ : Q.IsSymmetric := A.isSymmetric_adjoint_comp_self
  have hadj : LinearMap.adjoint A = A :=
    (LinearMap.isSymmetric_iff_isSelfAdjoint A).mp hA
  have hQb (j : Fin n) : Q (b j) = μ j • b j := by
    simp only [Q, LinearMap.comp_apply, hadj, hb, map_smul, smul_smul, μ, pow_two]
  have hmatrix : Q.toMatrix b.toBasis b.toBasis = Matrix.diagonal μ := by
    ext u v
    by_cases huv : u = v
    · subst v
      simp [LinearMap.toMatrix_apply, hQb]
    · simp [LinearMap.toMatrix_apply, hQb, huv]
  have hchar : Q.charpoly = ∏ j, (Polynomial.X - Polynomial.C (μ j)) := by
    rw [← Q.charpoly_toMatrix b.toBasis, hmatrix, Matrix.charpoly_diagonal]
  have hroots : Q.charpoly.roots =
      Multiset.map (RCLike.ofReal ∘ μ) Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod _ _ (by
      simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero])]
    simp
  have hspectrum : hQ.eigenvalues hn = μ := by
    rw [← List.ofFn_inj, ← hQ.sort_roots_charpoly_eq_eigenvalues hn]
    simp_rw [hroots, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn,
      Function.comp_def, RCLike.ofReal_re, Multiset.coe_sort]
    convert! List.mergeSort_of_pairwise ?_
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hμ.sortedGE_ofFn
  change A.singularValues i = _
  rw [A.singularValues_fin hn i]
  change Real.sqrt (hQ.eigenvalues hn i) = _
  rw [hspectrum, show μ i = _ from rfl, Real.sqrt_sq_eq_abs, he]

theorem pathKyFanSum {n k : ℕ} (hk : k ≤ n) :
    (∑ i : Fin k, (Matrix.toEuclideanLin ((SimpleGraph.pathGraph n).adjMatrix ℝ)).singularValues i) =
      ∑ i : Fin k, 2 * cos (foldedAngle (Fin.castLE hk i)) := by
  exact Finset.sum_congr rfl (fun i _ => pathSingularValues (Fin.castLE hk i))

#print axioms pathKyFanSum
#print axioms pathSingularList

end KyFanPath

