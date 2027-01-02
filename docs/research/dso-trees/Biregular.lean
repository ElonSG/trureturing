import D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.NumberTheory.FLT.Four
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.GCDMonoid.Basic
set_option autoImplicit false

namespace SomborSemiregular

private theorem side_square {a b t : ℕ} (hc : a.Coprime b) (h : a*b=t^2) :
    ∃ d : ℕ, a = d^2 := by
  have hg : IsUnit (gcd a b) := by
    change IsUnit (Nat.gcd _ _)
    rw [hc.gcd_eq_one]
    exact isUnit_one
  exact exists_eq_pow_of_mul_eq_pow hg h

private theorem no_square_coprime {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    ¬ IsSquare (a*b*(a^2+b^2)) := by
  rintro ⟨t,ht⟩
  have he : a*b*(a^2+b^2) = t^2 := ht.trans (sq t).symm
  have hg : (a*b).Coprime (a^2+b^2) := by
    apply Nat.coprime_mul_iff_left.mpr
    constructor
    · rw [show a^2+b^2 = b^2+a*a by ring,Nat.coprime_add_mul_right_right]
      exact hc.pow_right 2
    · rw [show a^2+b^2 = a^2+b*b by ring,Nat.coprime_add_mul_right_right]
      exact hc.symm.pow_right 2
  obtain ⟨z,hz⟩ := side_square hg he
  obtain ⟨c,hc'⟩ := side_square hg.symm ((mul_comm _ _).trans he)
  obtain ⟨x,hx⟩ := side_square hc hz
  obtain ⟨y,hy⟩ := side_square hc.symm ((mul_comm _ _).trans hz)
  have hx0 : (x:ℤ) ≠ 0 := by rw [hx] at ha; exact_mod_cast (by intro h; simp [h] at ha : x≠0)
  have hy0 : (y:ℤ) ≠ 0 := by rw [hy] at hb; exact_mod_cast (by intro h; simp [h] at hb : y≠0)
  apply not_fermat_42 (c:=(c:ℤ)) hx0 hy0
  rw [hx,hy] at hc'
  rw [show (x:ℤ)^4 = ((x:ℤ)^2)^2 by ring,show (y:ℤ)^4 = ((y:ℤ)^2)^2 by ring]
  exact_mod_cast hc'


theorem no_square {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ¬ IsSquare (a*b*(a^2+b^2)) := by
  obtain ⟨u,v,hc,hu,hv⟩ := Nat.exists_coprime a b
  let g := a.gcd b
  change a = u*g at hu
  change b = v*g at hv
  have hu' : 0 < u := by by_contra! he; rw [show u = 0 by omega,zero_mul] at hu; omega
  have hv' : 0 < v := by by_contra! he; rw [show v = 0 by omega,zero_mul] at hv; omega
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  rintro ⟨t,ht⟩
  rw [hu,hv,show u*g*(v*g)*((u*g)^2+(v*g)^2) =
    (g^2)^2 * (u*v*(u^2+v^2)) by ring,← pow_two] at ht
  have he : ((u*v*(u^2+v^2):ℕ):ℝ) = ((t:ℝ)/(g:ℝ)^2)^2 := by
    have hr : (g:ℝ)^4 * ((u*v*(u^2+v^2):ℕ):ℝ) = (t:ℝ)^2 := by
      simpa only [Nat.cast_mul,Nat.cast_pow,← pow_mul] using congrArg (fun n:ℕ => (n:ℝ)) ht
    rw [div_pow,eq_div_iff (by positivity),← pow_mul]
    simpa [mul_comm] using hr
  have hs := irrational_sqrt_natCast_iff.mpr (no_square_coprime hu' hv' hc)
  have hr : Real.sqrt ((u*v*(u^2+v^2):ℕ):ℝ) = (t:ℝ)/(g:ℝ)^2 := by
    rw [he,Real.sqrt_sq (by positivity)]
  exact hs.ne_rat ((t:ℚ)/(g:ℚ)^2) (by simpa using hr)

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

/-- A rational spectrum polynomial and an irrational weighted positive root of rational
square force the weighted sum of absolute roots to be irrational, provided the weight
also has rational square. A conjugation flipping that root (after weighting) strictly
decreases one term of the signed sum and preserves the multiset of absolute values. -/
private theorem spectral {n : ℕ} (eigs : Fin n → ℝ)
    (p : ℚ[X]) (hf : p.map (algebraMap ℚ ℝ) = ∏ i, (X - C (eigs i)))
    (hm : p.Monic) (j : Fin n) (hj : 0 < eigs j)
    (x : ℝ) (q : ℚ) (hx : x^2 = (q : ℝ))
    (hu : ∃ u : ℚ, (x*eigs j)^2 = (u : ℝ)) (hn : Irrational (x*eigs j)) :
    Irrational (x * ∑ i, |eigs i|) := by
  rintro ⟨z,hz⟩
  obtain ⟨u,hu⟩ := hu
  obtain ⟨σ,r,hr,hflip⟩ := flip _ u hu (fun ⟨y,hy⟩ => hn.ne_rat y hy)
  obtain ⟨b,hb,hperm⟩ := permute eigs p hf hm σ
  let d : K := ⟨(x:ℂ),mem_algebraicClosure_iff'.mpr
    (IsIntegral.of_pow (by decide : 0 < 2)
      (by rw [show (x:ℂ)^2 = algebraMap ℚ ℂ q by simpa using congrArg Complex.ofReal hx]
          exact isIntegral_algebraMap))⟩
  have hd : incl d = (x:ℂ) := rfl
  have hdn : d ≠ 0 := by
    intro he
    rw [he,map_zero] at hd
    exact hn.ne_rat 0 (by simp [show x = 0 by simpa using hd.symm])
  have hd2 : d^2 = algebraMap ℚ K q := by
    apply (show Function.Injective incl from incl.injective)
    rw [map_pow,hd,AlgHom.commutes]; simpa using congrArg Complex.ofReal hx
  have hσ : (σ d)^2 = d^2 := by rw [← map_pow,hd2,σ.commutes]
  obtain ⟨e,he,hs⟩ : ∃ e : K, (e = 1 ∨ e = -1) ∧ σ d = d*e := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hσ with h|h
    · exact ⟨1,Or.inl rfl,by simpa using h⟩
    · exact ⟨-1,Or.inr rfl,by simpa using h⟩
  have hjb : e * σ (b j) = -b j := by
    have h : d*b j = r := by
      apply (show Function.Injective incl from incl.injective)
      rw [map_mul,hb,hd,hr,Complex.ofReal_mul]
    apply mul_left_cancel₀ hdn
    rw [← mul_assoc,← hs,← map_mul,h,hflip,mul_neg,h]
  let w : Fin n → K := fun i => if eigs i < 0 then -b i else b i
  have hw (i : Fin n) : incl (w i) = (|eigs i| : ℝ) := by
    unfold w
    split
    next h => rw [map_neg,hb,abs_of_neg h,Complex.ofReal_neg]
    next h => rw [hb,abs_of_nonneg (le_of_not_gt h)]
  have heq : d * (∑ i, w i) = algebraMap ℚ K z := by
    apply (show Function.Injective incl from incl.injective)
    rw [map_mul,hd,map_sum,AlgHom.commutes]
    simp_rw [hw]
    simpa using congrArg Complex.ofReal hz.symm
  have he' : (∑ i, e*σ (w i)) = ∑ i, w i := by
    apply mul_left_cancel₀ hdn
    rw [← Finset.mul_sum,← map_sum,← mul_assoc,← hs,← map_mul,heq,σ.commutes]
  have hval : (∑ i, (incl (e*σ (w i))).re) = ∑ i, |eigs i| := by
    rw [← Complex.re_sum,← map_sum,he',map_sum]
    simp [hw]
  have hsum : (∑ i, |(incl (σ (b i))).re|) = ∑ i, |eigs i| := by
    have h := congrArg (fun s : Multiset K => (s.map fun t => |(incl t).re|).sum) hperm
    simp only [Multiset.map_map,Function.comp_def,hb,Complex.ofReal_re] at h
    exact h
  have hbound (i : Fin n) : (incl (e*σ (b i))).re ≤ |(incl (σ (b i))).re| ∧
      -(incl (e*σ (b i))).re ≤ |(incl (σ (b i))).re| := by
    rcases he with h|h
    · rw [h,one_mul]; exact ⟨le_abs_self _,neg_le_abs _⟩
    · rw [h,neg_one_mul,map_neg,Complex.neg_re,neg_neg]; exact ⟨neg_le_abs _,le_abs_self _⟩
  have hlt : (∑ i, (incl (e*σ (w i))).re) < ∑ i, |(incl (σ (b i))).re| := by
    apply Finset.sum_lt_sum
    · intro i _
      unfold w
      split
      · rw [map_neg,mul_neg,map_neg,Complex.neg_re]; exact (hbound i).2
      · exact (hbound i).1
    · refine ⟨j,Finset.mem_univ _,?_⟩
      rw [show w j = b j from ite_eq_right (not_lt.mpr hj.le),hjb,map_neg,hb,Complex.neg_re,
        Complex.ofReal_re]
      exact lt_of_lt_of_le (neg_lt_zero.mpr hj) (abs_nonneg _)
  rw [hval,hsum] at hlt
  exact lt_irrefl _ hlt
open D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation
variable {n a b : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

private theorem root (hd : ∀ i j, G.Adj i j → G.degree i * G.degree j = a*b)
    (v : Fin n) (hv : 0 < G.degree v) :
    (G.adjMatrix ℝ).charpoly.IsRoot (Real.sqrt ((a:ℝ)*b)) := by
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly,Matrix.scalar_apply,
    ← Matrix.exists_mulVec_eq_zero_iff]
  let x := fun i => Real.sqrt (G.degree i : ℝ)
  refine ⟨x,?_,?_⟩
  · intro h
    have h' : 0 < x v := by unfold x; positivity
    exact h'.ne' (congrFun h v)
  funext i
  rw [Matrix.sub_mulVec,Pi.sub_apply,Matrix.mulVec_diagonal,SimpleGraph.adjMatrix_mulVec_apply,
    Pi.zero_apply,sub_eq_zero]
  by_cases hi : 0 < G.degree i
  · apply mul_left_cancel₀ (by unfold x; positivity : x i ≠ 0)
    rw [Finset.mul_sum]
    have hsum (j) (hj : j ∈ G.neighborFinset i) : x i*x j = Real.sqrt ((a:ℝ)*b) := by
      unfold x
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      exact_mod_cast hd i j ((G.mem_neighborFinset i j).mp hj)
    rw [Finset.sum_congr rfl hsum,Finset.sum_const,nsmul_eq_mul,
      G.card_neighborFinset_eq_degree, mul_left_comm,← sq]
    unfold x
    rw [Real.sq_sqrt (by positivity),mul_comm]
  · have h0 : G.degree i = 0 := by omega
    have hne : G.neighborFinset i = ∅ := Finset.card_eq_zero.mp (by simpa using h0)
    simp [hne,x,h0]

private theorem scaled (ha : 0 < a) (hb : 0 < b)
    (hd : ∀ i j, G.Adj i j → G.degree i = a ∧ G.degree j=b ∨ G.degree i=b ∧ G.degree j=a) :
    G.adjMatrix ℝ = (((a:ℝ)+b)/Real.sqrt ((a:ℝ)^2+b^2)) • diminishedSomborMatrix G := by
  ext i j
  simp only [SimpleGraph.adjMatrix_apply,Matrix.smul_apply,smul_eq_mul,diminishedSomborMatrix]
  split
  next had =>
    rcases hd i j had with ⟨hi,hj⟩|⟨hi,hj⟩
    · rw [hi,hj]; field_simp
    · rw [hi,hj,add_comm ((b:ℝ)^2),add_comm (b:ℝ)]; field_simp
  next => rw [mul_zero]

/-- Includes semiregular bipartite graphs. The graph may have isolated vertices,
and the two degrees need not be distinct. -/
theorem irrational_biregular (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ha : 0 < a) (hb : 0 < b)
    (hd : ∀ i j, G.Adj i j → G.degree i = a ∧ G.degree j=b ∨ G.degree i=b ∧ G.degree j=a)
    (he : ∃ i j, G.Adj i j) : Irrational (diminishedSomborEnergy G) := by
  let x := Real.sqrt ((a:ℝ)^2+b^2)/((a:ℝ)+b)
  let k := Real.sqrt ((a:ℝ)*b)
  have hp : 0 < x := by unfold x; positivity
  have hk : 0 < k := by unfold k; positivity
  have h : (diminishedSomborMatrix G).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    simp only [Matrix.transpose_apply,diminishedSomborMatrix,G.adj_comm,add_comm]
  let eigs := fun i => x⁻¹ * h.eigenvalues i
  have ha' : (G.adjMatrix ℚ).map (algebraMap ℚ ℝ) = G.adjMatrix ℝ := by
    ext i j
    simp [SimpleGraph.adjMatrix_apply]
  have hf : (G.adjMatrix ℚ).charpoly.map (algebraMap ℚ ℝ) =
      ∏ i, (X - C (eigs i)) := by
    rw [← Matrix.charpoly_map,ha',scaled ha hb hd]
    conv_lhs => rw [h.spectral_theorem,← map_smul,Unitary.conjStarAlgAut_apply,
      Matrix.charpoly_mul_comm,← mul_assoc]
    simp [eigs,x,← Matrix.diagonal_smul,Matrix.charpoly_diagonal]
  obtain ⟨v,_,hv⟩ := he
  have hm (i j) (hij : G.Adj i j) : G.degree i*G.degree j = a*b := by
    rcases hd i j hij with ⟨hi,hj⟩|⟨hi,hj⟩ <;> rw [hi,hj]; ring
  have hr := root hm v hv.degree_pos_left
  rw [Polynomial.IsRoot.def,← ha',Matrix.charpoly_map,hf,Polynomial.eval_prod] at hr
  obtain ⟨j,_,heq⟩ := Finset.prod_eq_zero_iff.mp hr
  simp only [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,sub_eq_zero] at heq
  have hj : eigs j = k := heq.symm
  have hx : x^2 = (((a:ℚ)^2+b^2)/((a:ℚ)+b)^2 : ℚ) := by
    unfold x
    rw [div_pow,Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  have hu : ∃ u : ℚ, (x*eigs j)^2 = (u : ℝ) := by
    refine ⟨(((a:ℚ)^2+b^2)/((a:ℚ)+b)^2)*(a*b),?_⟩
    rw [mul_pow,hx,hj,show k^2 = (a:ℝ)*b from Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  have hn : Irrational (x*eigs j) := by
    have hn := irrational_sqrt_natCast_iff.mpr (no_square ha hb)
    rw [hj,show x*k = Real.sqrt ((a*b*(a^2+b^2):ℕ):ℝ) / (((a:ℚ)+b : ℚ):ℝ) by
      unfold x k
      push_cast
      rw [Real.sqrt_mul (by positivity : 0 ≤ (a:ℝ)*b),div_mul_eq_mul_div,mul_comm]]
    rintro ⟨z,hz⟩
    apply hn.ne_rat (z*((a:ℚ)+b))
    rw [Rat.cast_mul]
    exact (div_eq_iff (by positivity)).mp hz.symm
  have hi := spectral eigs _ hf (G.adjMatrix ℚ).charpoly_monic j (hj.symm ▸ hk) x _ hx hu hn
  simp only [eigs,abs_mul,abs_of_pos (inv_pos.mpr hp),← Finset.mul_sum,
    ← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul] at hi
  exact hi

#print axioms irrational_biregular
end SomborSemiregular
