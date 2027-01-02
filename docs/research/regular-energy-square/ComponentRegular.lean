/-
A componentwise regular case of Movahedi, arXiv:2508.06531v1, Conjecture 5.1.
Definitions from the frozen graph dossier, extended by a Galois argument.
The full conjecture has an edgeless counterexample.
-/
import D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation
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

namespace D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation
open Polynomial Matrix


private abbrev K := ↥(algebraicClosure ℚ ℂ)
private noncomputable abbrev incl := (algebraicClosure ℚ ℂ).val

attribute [local instance] IsAlgClosure.isAlgClosed

private theorem flip : ∃ σ : K ≃ₐ[ℚ] K, ∃ r : K, incl r = (Real.sqrt 2 : ℂ) ∧ σ r = -r := by
  have hr : (Real.sqrt 2 : ℂ)^2 = 2 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  let r : K := ⟨(Real.sqrt 2 : ℂ),mem_algebraicClosure_iff'.mpr
    (IsIntegral.of_pow (by decide : 0 < 2) (by rw [hr]; simpa using (isIntegral_natCast (R := ℚ) (B := ℂ) 2)))⟩
  have hsep : IsSeparable ℚ r := Algebra.IsSeparable.isSeparable ℚ r
  have hn : r ∉ (⊥ : IntermediateField ℚ K) := by
    rw [IntermediateField.mem_bot]
    rintro ⟨q,hq⟩
    have h := congrArg incl hq
    change incl (algebraMap ℚ K q) = (Real.sqrt 2 : ℂ) at h
    rw [AlgHom.commutes] at h
    exact irrational_sqrt_two.ne_rat q (by apply Complex.ofReal_injective; simpa using h.symm)
  obtain ⟨y,hy,hc⟩ := (notMem_iff_exists_ne_and_isConjRoot hsep
    (IsAlgClosed.splits _)).mp hn
  obtain ⟨σ,hσ⟩ := hc.symm.exists_algEquiv
  refine ⟨σ,r,rfl,?_⟩
  have hrr : r^2 = 2 := by apply (show Function.Injective incl from incl.injective); rw [map_pow,map_ofNat]; exact hr
  have he : (σ r)^2 = r^2 := by rw [← map_pow,hrr,map_ofNat]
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

private theorem obstruction {n k : ℕ} (hk : 0 < k) (eigs : Fin n → ℝ)
    (p : ℚ[X]) (hf : p.map (algebraMap ℚ ℝ) = ∏ i, (X - C (eigs i)))
    (hm : p.Monic) (hj : ∃ j, eigs j = k) (z : ℤ) :
    (∑ i, |eigs i|) ≠ (z : ℝ) * Real.sqrt 2 := by
  intro hz
  obtain ⟨σ,r,hr,hflip⟩ := flip
  obtain ⟨b,hb,hperm⟩ := permute eigs p hf hm σ
  obtain ⟨j,hj⟩ := hj
  let w : Fin n → K := fun i => if eigs i < 0 then -b i else b i
  have he : (∑ i, w i) = (z : K) * r := by
    apply (show Function.Injective incl from incl.injective)
    rw [map_sum,map_mul,map_intCast,hr]
    have hw (i : Fin n) : incl (w i) = (|eigs i| : ℝ) := by
      unfold w
      split
      next h => rw [map_neg,hb,abs_of_neg h,Complex.ofReal_neg]
      next h => rw [hb,abs_of_nonneg (le_of_not_gt h)]
    simp_rw [hw]
    exact_mod_cast hz
  have hflipE := congrArg σ he
  rw [map_sum,map_mul,map_intCast,hflip] at hflipE
  have hval : (∑ i, (incl (σ (w i))).re) = - ∑ i, |eigs i| := by
    rw [← Complex.re_sum,← map_sum,hflipE,map_mul,map_intCast,map_neg,hr,hz]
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


private theorem scaled {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hd : ∀ i j, G.Adj i j → G.degree i = G.degree j) :
    G.adjMatrix ℝ = Real.sqrt 2 • diminishedSomborMatrix G := by
  ext i j
  simp only [SimpleGraph.adjMatrix_apply,Matrix.smul_apply,smul_eq_mul,diminishedSomborMatrix]
  split
  next had =>
    have hkp : (0 : ℝ) < G.degree j := by exact_mod_cast had.symm.degree_pos_left
    rw [hd i j had,← two_mul,← two_mul,Real.sqrt_mul (by norm_num),Real.sqrt_sq hkp.le,
      ← mul_div_assoc,← mul_assoc,← pow_two,Real.sq_sqrt (by norm_num)]
    exact (div_self (by positivity : 2*(G.degree j:ℝ) ≠ 0)).symm
  next => rw [mul_zero]

private theorem factored {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hd : ∀ i j, G.Adj i j → G.degree i = G.degree j)
    (h : (diminishedSomborMatrix G).IsHermitian) :
    (G.adjMatrix ℚ).charpoly.map (algebraMap ℚ ℝ) =
      ∏ i, (X - C (Real.sqrt 2 * h.eigenvalues i)) := by
  have ha : (G.adjMatrix ℚ).map (algebraMap ℚ ℝ) = G.adjMatrix ℝ := by
    ext i j
    simp [SimpleGraph.adjMatrix_apply]
  rw [← Matrix.charpoly_map,ha,scaled hd]
  conv_lhs => rw [h.spectral_theorem,← map_smul,Unitary.conjStarAlgAut_apply,
    Matrix.charpoly_mul_comm,← mul_assoc]
  simp [← Matrix.diagonal_smul,Matrix.charpoly_diagonal]
private theorem layer_root {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hd : ∀ i j, G.Adj i j → G.degree i = G.degree j) (v : Fin n) :
    (G.adjMatrix ℝ).charpoly.IsRoot (G.degree v : ℝ) := by
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly,Matrix.scalar_apply,
    ← Matrix.exists_mulVec_eq_zero_iff]
  let x := fun i => if G.degree i = G.degree v then (1:ℝ) else 0
  refine ⟨x,fun e => (one_ne_zero : (1:ℝ) ≠ 0) (by simpa [x] using congrFun e v),?_⟩
  funext i
  rw [Matrix.sub_mulVec,Pi.sub_apply,Matrix.mulVec_diagonal,SimpleGraph.adjMatrix_mulVec_apply]
  have hs : (∑ j ∈ G.neighborFinset i, x j) = ∑ _j ∈ G.neighborFinset i, x i := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [show x j = x i by simp only [x,hd i j ((G.mem_neighborFinset i j).mp hj)]]
  rw [hs]
  by_cases he : G.degree i = G.degree v
  · simp [he,x]
  · simp [he,x]

theorem layer_noninteger {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hd : ∀ i j, G.Adj i j → G.degree i = G.degree j) (v : Fin n) (hk : 0 < G.degree v)
    (z : ℤ) : diminishedSomborEnergy G ≠ (z : ℝ) := by
  let k := G.degree v
  have h : (diminishedSomborMatrix G).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    simp only [Matrix.transpose_apply,diminishedSomborMatrix,G.adj_comm,add_comm]
  let eigs := fun i => Real.sqrt 2 * h.eigenvalues i
  have hf := factored hd h
  have hj : ∃ j, eigs j = k := by
    have he := layer_root hd v
    have ha : (G.adjMatrix ℚ).map (algebraMap ℚ ℝ) = G.adjMatrix ℝ := by
      ext i j
      simp [SimpleGraph.adjMatrix_apply]
    rw [Polynomial.IsRoot.def,← ha,Matrix.charpoly_map,hf,Polynomial.eval_prod] at he
    obtain ⟨j,_,heq⟩ := Finset.prod_eq_zero_iff.mp he
    refine ⟨j,?_⟩
    simp only [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,sub_eq_zero] at heq
    exact heq.symm
  intro he
  apply obstruction hk eigs _ hf (G.adjMatrix ℚ).charpoly_monic hj z
  change ∑ i, |h.eigenvalues i| = (z : ℝ) at he
  simp only [eigs,abs_mul,abs_of_nonneg (Real.sqrt_nonneg (2:ℝ)),← Finset.mul_sum,he,mul_comm]

/-- The degrees may vary between components, and isolated vertices are allowed. -/
theorem component_regular_case {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hd : ∀ i j, G.Adj i j → G.degree i = G.degree j) (he : ∃ i j, G.Adj i j) :
    ¬ ∃ z : ℤ, diminishedSomborEnergy G = (z : ℝ) := by
  obtain ⟨i,_,hi⟩ := he
  rintro ⟨z,h⟩
  exact layer_noninteger G hd i hi.degree_pos_left z h

/-- The regular positive-degree subquestion of the repository dossier. -/
theorem regular_case (n : ℕ) (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : ℕ) (hk : 1 ≤ k) (hd : ∀ v, G.degree v = k) :
    ¬ ∃ z : ℤ, diminishedSomborEnergy G = (z : ℝ) := by
  have h : 0 < G.degree ⟨0,hn⟩ := by rw [hd]; exact hk
  rintro ⟨z,hz⟩
  exact layer_noninteger G (fun i j _ => (hd i).trans (hd j).symm) _ h z hz

#print axioms component_regular_case
#print axioms regular_case
end D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation
