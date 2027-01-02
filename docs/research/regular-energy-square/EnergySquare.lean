import D5.S3.Combinatorics.Graph.SubgroupGenerating.CyclicExtensionRefutation
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.Finite

set_option autoImplicit false

namespace RegularEnergySquare
open Polynomial Matrix


private abbrev K := ↥(algebraicClosure ℚ ℂ)
private noncomputable abbrev incl := (algebraicClosure ℚ ℂ).val

attribute [local instance] IsAlgClosure.isAlgClosed

private theorem flip (x : ℝ) (q : ℚ) (hq : x^2 = (q : ℝ)) (hx : ¬ ∃ z : ℚ, x = z) :
    ∃ σ : K ≃ₐ[ℚ] K, ∃ r : K, incl r = (x : ℂ) ∧ σ r = -r := by
  have hr : (x : ℂ)^2 = (algebraMap ℚ ℂ) q := by simpa using congrArg Complex.ofReal hq
  let r : K := ⟨(x : ℂ),mem_algebraicClosure_iff'.mpr
    (IsIntegral.of_pow (by decide : 0 < 2) (by rw [hr]; exact isIntegral_algebraMap))⟩
  have hsep : IsSeparable ℚ r := Algebra.IsSeparable.isSeparable ℚ r
  have hn : r ∉ (⊥ : IntermediateField ℚ K) := by
    rw [IntermediateField.mem_bot]
    rintro ⟨z,hz⟩
    have h := congrArg incl hz
    change incl (algebraMap ℚ K z) = (x : ℂ) at h
    rw [AlgHom.commutes] at h
    exact hx ⟨z,by apply Complex.ofReal_injective; simpa using h.symm⟩
  obtain ⟨y,hy,hc⟩ := (notMem_iff_exists_ne_and_isConjRoot hsep
    (IsAlgClosed.splits _)).mp hn
  obtain ⟨σ,hσ⟩ := hc.symm.exists_algEquiv
  refine ⟨σ,r,rfl,?_⟩
  have hrr : r^2 = algebraMap ℚ K q := by
    apply (show Function.Injective incl from incl.injective)
    rw [map_pow,AlgHom.commutes]; exact hr
  have he : (σ r)^2 = r^2 := by rw [← map_pow,hrr,σ.commutes]
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left (by rw [hσ]; exact Ne.symm hy)



private theorem permute {n : ℕ} (eigs : Fin n → ℝ) (p : ℚ[X])
    (hf : p.map (algebraMap ℚ ℝ) = ∏ i, (X - C (eigs i))) (hm : p.Monic)
    (σ : K ≃ₐ[ℚ] K) :
    ∃ b : Fin n → K, (∀ i, incl (b i) = (eigs i : ℂ)) ∧
      Multiset.map (fun i => σ (b i)) Finset.univ.val = Multiset.map b Finset.univ.val := by
  have hc : p.map (algebraMap ℚ ℂ) = ∏ i, (X - C (eigs i : ℂ)) := by
    have he := congrArg (Polynomial.map Complex.ofRealHom) hf
    rw [Polynomial.map_map] at he
    have hcomm : Complex.ofRealHom.comp (algebraMap ℚ ℝ) = algebraMap ℚ ℂ := by ext; simp
    rw [hcomm] at he
    simpa [Polynomial.map_prod] using he
  have hb (i : Fin n) : (eigs i : ℂ) ∈ algebraicClosure ℚ ℂ := by
    apply mem_algebraicClosure_iff'.mpr
    refine ⟨p,hm,?_⟩
    rw [← Polynomial.eval_map,hc,Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp
  let b : Fin n → K := fun i => ⟨_,hb i⟩
  have hpk : p.map (algebraMap ℚ K) = ∏ i, (X - C (b i)) := by
    apply Polynomial.map_injective incl.toRingHom incl.injective
    rw [Polynomial.map_map]
    have hrs : incl.toRingHom.comp (algebraMap ℚ K) = algebraMap ℚ ℂ := by
      ext; exact incl.commutes _
    rw [hrs,hc,Polynomial.map_prod]
    simp [b,incl]
  have hσ : ∏ i, (X - C (σ (b i))) = ∏ i, (X - C (b i)) := by
    have hh := congrArg (Polynomial.map σ.toAlgHom.toRingHom) hpk
    rw [Polynomial.map_map] at hh
    have hrs : σ.toAlgHom.toRingHom.comp (algebraMap ℚ K) = algebraMap ℚ K := by
      apply RingHom.ext; intro x; exact σ.commutes _
    rw [hrs,hpk,Polynomial.map_prod] at hh
    simpa using hh.symm
  refine ⟨b,fun _ => rfl,?_⟩
  have hr := congrArg Polynomial.roots hσ
  rw [Polynomial.roots_prod _ _ (by simp [Finset.prod_ne_zero_iff,Polynomial.X_sub_C_ne_zero]),
      Polynomial.roots_prod _ _ (by simp [Finset.prod_ne_zero_iff,Polynomial.X_sub_C_ne_zero])] at hr
  simpa using hr

theorem rational_energy {n k : ℕ} (hk : 0 < k) (eigs : Fin n → ℝ)
    (p : ℚ[X]) (hf : p.map (algebraMap ℚ ℝ) = ∏ i, (X - C (eigs i)))
    (hm : p.Monic) (hj : ∃ j, eigs j = k)
    (hsq : ∃ q : ℚ, (∑ i, |eigs i|)^2 = (q : ℝ)) :
    ∃ r : ℚ, (∑ i, |eigs i|) = (r : ℝ) := by
  by_contra hn
  obtain ⟨q,hq⟩ := hsq
  obtain ⟨σ,r,hr,hflip⟩ := flip _ q hq hn
  obtain ⟨b,hb,hperm⟩ := permute eigs p hf hm σ
  obtain ⟨j,hj⟩ := hj
  let w : Fin n → K := fun i => if eigs i < 0 then -b i else b i
  have he : (∑ i, w i) = r := by
    apply (show Function.Injective incl from incl.injective)
    rw [map_sum,hr]
    have hw (i : Fin n) : incl (w i) = (|eigs i| : ℝ) := by
      unfold w
      split
      next h => rw [map_neg,hb,abs_of_neg h,Complex.ofReal_neg]
      next h => rw [hb,abs_of_nonneg (le_of_not_gt h)]
    simp_rw [hw]
    simp
  have hflipE := congrArg σ he
  rw [map_sum,hflip] at hflipE
  have hval : (∑ i, (incl (σ (w i))).re) = - ∑ i, |eigs i| := by
    rw [← Complex.re_sum,← map_sum,hflipE,map_neg,hr]
    simp
  have hsum : (∑ i, |(incl (σ (b i))).re|) = ∑ i, |eigs i| := by
    have h := congrArg (fun s : Multiset K => (s.map fun x => |(incl x).re|).sum) hperm
    simp only [Multiset.map_map,Function.comp_def,hb,Complex.ofReal_re] at h
    exact h
  have hs : (∑ i, -(incl (σ (w i))).re) < ∑ i, |(incl (σ (b i))).re| := by
    apply Finset.sum_lt_sum
    · intro i _
      simp only [w]
      split
      · rw [map_neg,map_neg,Complex.neg_re,neg_neg]
        exact le_abs_self _
      · exact neg_le_abs _
    · refine ⟨j,Finset.mem_univ _,?_⟩
      have hbj : b j = k := by
        apply (show Function.Injective incl from incl.injective)
        rw [hb,hj,map_natCast,Complex.ofReal_natCast]
      have hpos : 0 < (k : ℝ) := by exact_mod_cast hk
      simp [w,hj,hbj,abs_of_pos hpos,not_lt.mpr hpos.le]
      linarith
  rw [Finset.sum_neg_distrib,hval,neg_neg,hsum] at hs
  exact (lt_irrefl _ hs)



private theorem twice_integral {n : ℕ} (eigs : Fin n → ℝ) (p : ℤ[X])
    (hf : p.map (algebraMap ℤ ℝ) = ∏ i, (X - C (eigs i))) (hm : p.Monic)
    (hz : ∑ i, eigs i = 0) (he : ∃ q : ℚ, (∑ i, |eigs i|) = (q : ℝ)) :
    ∃ z : ℤ, (∑ i, |eigs i|) = 2 * (z : ℝ) := by
  have hi (i : Fin n) : IsIntegral ℤ (eigs i) := by
    refine ⟨p,hm,?_⟩
    rw [← Polynomial.eval_map,hf,Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp
  let y (i : Fin n) := max (eigs i) 0
  have hy : IsIntegral ℤ (∑ i, y i) := by
    refine IsIntegral.sum y (fun i _ => ?_)
    rcases le_total 0 (eigs i) with h|h
    · simpa only [y,max_eq_left h] using hi i
    · simp only [y,max_eq_right h]
      exact isIntegral_zero
  have hhalf : 2 * (∑ i, y i) = ∑ i, |eigs i| := by
    rw [Finset.mul_sum,← zero_add (∑ i, |eigs i|),← hz,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases le_total 0 (eigs i) with h|h
    · rw [abs_of_nonneg h]; simp only [y,max_eq_left h,two_mul]
    · rw [abs_of_nonpos h]; simp only [y,max_eq_right h,mul_zero,add_neg_cancel]
  obtain ⟨q,hq⟩ := he
  have hcast : (algebraMap ℚ ℝ) (q/2) = ∑ i, y i := by
    rw [map_div₀,map_ofNat,show algebraMap ℚ ℝ q = (q:ℝ) by simp,← hq,← hhalf]
    ring
  have hiq : IsIntegral ℤ (q/2 : ℚ) := IsIntegral.tower_bot
    (show Function.Injective (algebraMap ℚ ℝ) from (algebraMap ℚ ℝ).injective) (by rwa [hcast])
  obtain ⟨z,hz'⟩ := IsIntegrallyClosed.isIntegral_iff.mp hiq
  refine ⟨z,?_⟩
  rw [← hhalf,← hcast,← hz']
  simp

theorem even_energy {n k : ℕ} (hk : 0 < k) (eigs : Fin n → ℝ)
    (p : ℤ[X]) (hf : p.map (algebraMap ℤ ℝ) = ∏ i, (X - C (eigs i)))
    (hm : p.Monic) (hz : ∑ i, eigs i = 0) (hj : ∃ i, eigs i = k)
    (hsq : ∃ q : ℚ, (∑ i, |eigs i|)^2 = (q : ℝ)) :
    ∃ z : ℤ, (∑ i, |eigs i|) = 2 * (z : ℝ) := by
  have hp : (p.map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℝ) = ∏ i, (X - C (eigs i)) := by
    rw [Polynomial.map_map,← IsScalarTower.algebraMap_eq ℤ ℚ ℝ,hf]

  exact twice_integral eigs p hf hm hz
    (rational_energy hk eigs _ hp (hm.map _) hj hsq)

open SimpleGraph

theorem adjacency_energy_square {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : (G.adjMatrix ℝ).IsHermitian)
    {k : ℕ} (hk : 0 < k) (hr : (G.adjMatrix ℝ).charpoly.IsRoot (k : ℝ))
    (hsq : ∃ q : ℚ, (∑ i, |h.eigenvalues i|)^2 = (q : ℝ)) :
    ∃ z : ℤ, (∑ i, |h.eigenvalues i|) = 2 * (z : ℝ) := by
  have hm : (G.adjMatrix ℤ).map (algebraMap ℤ ℝ) = G.adjMatrix ℝ := by
    ext i j
    simp [SimpleGraph.adjMatrix_apply]
  have hf : (G.adjMatrix ℤ).charpoly.map (algebraMap ℤ ℝ) =
      ∏ i, (X - C (h.eigenvalues i)) := by
    rw [← Matrix.charpoly_map,hm,h.charpoly_eq]
    rfl
  have hz : ∑ i, h.eigenvalues i = 0 := by
    have hh := h.trace_eq_sum_eigenvalues
    have hz : (G.adjMatrix ℝ).trace = 0 := by
      simp [Matrix.trace,Matrix.diag,SimpleGraph.adjMatrix_apply]
    exact hh.symm.trans hz
  have hj : ∃ i, h.eigenvalues i = k := by
    rw [Polynomial.IsRoot.def,h.charpoly_eq,Polynomial.eval_prod] at hr
    obtain ⟨i,_,heq⟩ := Finset.prod_eq_zero_iff.mp hr
    simp only [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,sub_eq_zero] at heq
    exact ⟨i,heq.symm⟩
  let e := Fintype.equivFin V
  let vals (i : Fin (Fintype.card V)) := h.eigenvalues (e.symm i)
  have hv : (∑ i, |vals i|) = ∑ i, |h.eigenvalues i| := e.symm.sum_comp (fun v => |h.eigenvalues v|)
  rw [← hv] at hsq ⊢
  apply even_energy hk vals (G.adjMatrix ℤ).charpoly _ (G.adjMatrix ℤ).charpoly_monic _ _ hsq
  · exact hf.trans (e.symm.prod_comp (fun i => X - C (h.eigenvalues i))).symm
  · exact (e.symm.sum_comp _).trans hz
  · obtain ⟨i,hi⟩ := hj
    exact ⟨e i,by simpa [vals]⟩

#print axioms adjacency_energy_square
end RegularEnergySquare

namespace RegularEnergySquare
open Polynomial Matrix SimpleGraph

theorem root_regular {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (h : G.IsRegularOfDegree k) :
    (G.adjMatrix ℝ).charpoly.IsRoot (k : ℝ) := by
  rw [Polynomial.IsRoot.def,Matrix.eval_charpoly,Matrix.scalar_apply,
    ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun _ => 1, ?_, ?_⟩
  · intro e
    inhabit V
    exact (one_ne_zero : (1:ℝ) ≠ 0) (congrFun e default)
  · funext i
    rw [Matrix.sub_mulVec,Pi.sub_apply,Matrix.mulVec_diagonal,SimpleGraph.adjMatrix_mulVec_apply]
    simp [h i]

end RegularEnergySquare

namespace RegularEnergySquare
open Polynomial Matrix SimpleGraph
open D5.S3.Combinatorics.Graph.SubgroupGenerating.CyclicExtensionRefutation
  (graphEnergy graphSpectrum MatrixKind sourceMatrix source_matrix_isHermitian)

theorem even_adjacency_energy_of_regular {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {k : ℕ} (hk : 0 < k) (hr : ∀ v, Nat.card (G.neighborSet v) = k)
    (hsq : ∃ q : ℚ, (graphEnergy G .adjacency)^2 = (q : ℝ)) :
    ∃ z : ℤ, graphEnergy G .adjacency = 2 * (z : ℝ) := by
  classical
  have ha : sourceMatrix G .adjacency = G.adjMatrix ℝ := by
    ext i j
    simp [sourceMatrix]
  let hA := source_matrix_isHermitian G .adjacency
  let h : (G.adjMatrix ℝ).IsHermitian := ha ▸ hA
  have hs : graphEnergy G .adjacency = ∑ i, |h.eigenvalues i| := by
    unfold graphEnergy graphSpectrum
    have tr {M N : Matrix V V ℝ} (e : M = N) (hM : M.IsHermitian) :
        (e ▸ hM : N.IsHermitian).eigenvalues = hM.eigenvalues := by cases e; rfl
    have hd : h.eigenvalues = hA.eigenvalues := tr ha hA
    simp only [sub_zero,RCLike.ofReal_real_eq_id]
    change ((Finset.univ.val.map hA.eigenvalues).map abs).sum = ∑ i, |h.eigenvalues i|
    rw [hd,Multiset.map_map]
    rfl
  rw [hs] at hsq ⊢
  cases isEmpty_or_nonempty V with
  | inl hi =>
    let := hi
    exact ⟨0,by simp⟩
  | inr hn =>
    let := hn
    have hreg : G.IsRegularOfDegree k := by
      intro v
      rw [← hr v, ← G.card_neighborSet_eq_degree v, Nat.card_eq_fintype_card]
    exact adjacency_energy_square G h hk (root_regular G hreg) hsq

/-- The strengthening of the regular-graph exclusion includes the edgeless case. -/
theorem regular_even {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (hr : G.IsRegularOfDegree k)
    (hsq : ∃ q : ℚ, (graphEnergy G .adjacency)^2 = (q : ℝ)) :
    ∃ z : ℤ, graphEnergy G .adjacency = 2 * (z : ℝ) := by
  by_cases hk : 0 < k
  · refine even_adjacency_energy_of_regular G hk ?_ hsq
    intro v
    rw [Nat.card_eq_fintype_card,G.card_neighborSet_eq_degree]
    exact hr v
  have hzero : sourceMatrix G .adjacency = 0 := by
    classical
    ext i j
    have h : ¬ G.Adj i j := by
      intro ha
      exact hk ((hr i) ▸ ha.degree_pos_left)
    simp [sourceMatrix,SimpleGraph.adjMatrix_apply,h]
  have hz : (source_matrix_isHermitian G .adjacency).eigenvalues = 0 :=
    (source_matrix_isHermitian G .adjacency).eigenvalues_eq_zero_iff.mpr hzero
  refine ⟨0,?_⟩
  unfold graphEnergy graphSpectrum
  simp only [sub_zero,RCLike.ofReal_real_eq_id]
  change ((Finset.univ.val.map (source_matrix_isHermitian G .adjacency).eigenvalues).map abs).sum = _
  rw [hz]
  simp

#print axioms regular_even
end RegularEnergySquare
