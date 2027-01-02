import OneArm
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.RingTheory.Polynomial.RationalRoot
import D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Analysis.Matrix.Spectrum

set_option autoImplicit false
namespace TwinTransfer
open Polynomial Matrix
open D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation
attribute [local instance] IsAlgClosure.isAlgClosed
private abbrev K := ↥(algebraicClosure ℚ ℂ)
private noncomputable abbrev incl := (algebraicClosure ℚ ℂ).val

variable {n : ℕ}
private theorem switched (G : SimpleGraph (Fin n)) (ht : G.IsAcyclic)
    (A C : Matrix (Fin n) (Fin n) K)
    (ha : ∀ i j, A i j = A j i) (hc : ∀ i j, C i j = C j i)
    (hz : ∀ i j, ¬ G.Adj i j → A i j = 0)
    (hsq : ∀ i j, A i j ^ 2 = C i j ^ 2) :
    C.charpoly = A.charpoly := by
  classical
  have build (s : Finset (Fin n × Fin n)) : ∃ d : Fin n → K, (∀ i, d i * d i = 1) ∧
      ∀ p ∈ s, C p.1 p.2 = d p.1 * A p.1 p.2 * d p.2 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 1,by simp,by simp⟩
    | @insert e s _ ih =>
      obtain ⟨u,v⟩ := e
      obtain ⟨d,hd,h⟩ := ih
      by_cases he : C u v = d u * A u v * d v
      · refine ⟨d,hd,?_⟩
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl|h'
        · exact he
        · exact h _ h'
      have hw : C u v = -(d u * A u v * d v) := by
        apply (sq_eq_sq_iff_eq_or_eq_neg.mp ?_).resolve_left he
        rw [mul_pow,mul_pow,pow_two (d u),pow_two (d v),hd,hd,one_mul,mul_one,hsq]
      have huv : G.Adj u v := by
        by_contra hn
        specialize hz u v hn
        rw [hz,mul_zero,zero_mul] at hw he
        exact he (hw.trans neg_zero)
      let P := fun x => (G.deleteEdges {s(u,v)}).Reachable u x
      have hu : P u := SimpleGraph.Reachable.rfl
      have hv : ¬ P v := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp ht huv
      let g := fun i => if P i then -d i else d i
      refine ⟨g,fun i => by unfold g; split <;> simp [hd],?_⟩
      intro p hp
      obtain ⟨x,y⟩ := p
      rcases Finset.mem_insert.mp hp with e | hmem
      · cases e
        simpa [g,hu,hv] using hw
      have hh : C x y = d x * A x y * d y := h _ hmem
      change C x y = g x * A x y * g y
      by_cases hxy : G.Adj x y
      · by_cases hen : s(x,y) = s(u,v)
        · rcases Sym2.eq_iff.mp hen with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact (he hh).elim
          · rw [hc,ha] at hh
            exact (he (by rw [hh]; ac_rfl)).elim
        have hr : (G.deleteEdges {s(u,v)}).Adj x y :=
          SimpleGraph.deleteEdges_adj.mpr ⟨hxy,by simpa using hen⟩
        have hp : P x ↔ P y := ⟨fun hx => hx.trans hr.reachable,
          fun hy => hy.trans hr.symm.reachable⟩
        by_cases hx : P x
        · simp [g,hx,hp.mp hx,hh]
        · simp [g,hx,mt hp.mpr hx,hh]
      · rw [hh,hz x y hxy]
        simp
  obtain ⟨d,hd,hs⟩ := build Finset.univ
  have hm : C = diagonal d * A * diagonal d := by
    apply Matrix.ext; intro i j
    rw [mul_diagonal,diagonal_mul]
    exact hs (i,j) (Finset.mem_univ _)
  rw [hm,Matrix.charpoly_mul_comm,← mul_assoc,diagonal_mul_diagonal]
  simp [hd]

private theorem entry_alg (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i j : Fin n) :
    ∃ q : ℚ, (diminishedSomborMatrix G i j : ℂ)^2 = (q : ℂ) := by
  unfold diminishedSomborMatrix
  split
  · refine ⟨((G.degree i : ℚ)^2+(G.degree j : ℚ)^2) / ((G.degree i : ℚ)+(G.degree j : ℚ))^2,?_⟩
    rw [← Complex.ofReal_pow,div_pow,Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  · exact ⟨0,by simp⟩

private theorem permuteTree (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ht : G.IsAcyclic) (h : (diminishedSomborMatrix G).IsHermitian)
    (σ : K ≃ₐ[ℚ] K) :
    ∃ b : Fin n → K, (∀ i, incl (b i) = (h.eigenvalues i : ℂ)) ∧
      Multiset.map (fun i => σ (b i)) Finset.univ.val =
        Multiset.map b Finset.univ.val := by
  let M := diminishedSomborMatrix G
  have alg (i j : Fin n) : (M i j : ℂ) ∈ algebraicClosure ℚ ℂ := by
    obtain ⟨q,hq⟩ := entry_alg G i j
    exact mem_algebraicClosure_iff'.mpr (IsIntegral.of_pow (by decide : 0 < 2)
      (by unfold M; rw [hq]; simpa using (isIntegral_algebraMap (R:=ℚ) (A:=ℂ) (x:=q))))
  let A : Matrix (Fin n) (Fin n) K := fun i j => ⟨_,alg i j⟩
  have inclA (i j) : incl (A i j) = (M i j : ℂ) := rfl
  have sym (i j) : A i j = A j i := by
    apply (show Function.Injective incl from incl.injective)
    rw [inclA,inclA]
    simp only [M,diminishedSomborMatrix,G.adj_comm,add_comm]
  have hz (i j) (hn : ¬ G.Adj i j) : A i j = 0 := by
    apply (show Function.Injective incl from incl.injective)
    simp only [inclA,M,diminishedSomborMatrix,ite_eq_right hn,Complex.ofReal_zero,map_zero]
  have hsq (i j) : A i j ^ 2 = (A.map σ i j)^2 := by
    obtain ⟨q,hq⟩ := entry_alg G i j
    have hrat : A i j ^ 2 = algebraMap ℚ K q := by
      apply (show Function.Injective incl from incl.injective)
      rw [map_pow,inclA,AlgHom.commutes]
      simpa using hq
    rw [Matrix.map_apply,← map_pow,hrat,σ.commutes]
  have hchar : A.charpoly.map σ.toAlgHom.toRingHom = A.charpoly := by
    rw [← Matrix.charpoly_map]
    exact switched G ht A (A.map σ) sym
      (fun i j => congrArg σ (sym i j)) hz hsq
  have he : A.charpoly.map incl.toRingHom =
      ∏ i, (X - C (h.eigenvalues i : ℂ)) := by
    have hf : A.map incl.toRingHom = M.map Complex.ofRealHom := by ext; rfl
    rw [← Matrix.charpoly_map,hf,Matrix.charpoly_map]
    unfold M
    rw [h.charpoly_eq,Polynomial.map_prod]
    simp
  have heq : (A.charpoly.roots.map incl) =
      Multiset.map (fun i => (h.eigenvalues i : ℂ)) Finset.univ.val := by
    have he' := congrArg Polynomial.roots he
    rw [(IsAlgClosed.splits _).roots_map,Polynomial.roots_prod _ _
      (by simp [Finset.prod_ne_zero_iff,Polynomial.X_sub_C_ne_zero])] at he'
    simpa using he'
  have hmem (i : Fin n) : ∃ z : K, incl z = (h.eigenvalues i : ℂ) := by
    have hh : (h.eigenvalues i : ℂ) ∈ A.charpoly.roots.map incl := by
      rw [heq]; exact Multiset.mem_map.mpr ⟨i,by simp,rfl⟩
    obtain ⟨z,_,hz⟩ := Multiset.mem_map.mp hh
    exact ⟨z,hz⟩
  choose b hb using hmem
  have hbr : A.charpoly.roots = Multiset.map b Finset.univ.val := by
    apply Multiset.map_injective (show Function.Injective incl from incl.injective)
    rw [heq]
    simp only [Multiset.map_map,Function.comp_def,hb]
  refine ⟨b,hb,?_⟩
  have hr := congrArg Polynomial.roots hchar
  rw [(IsAlgClosed.splits _).roots_map,hbr] at hr
  rw [Multiset.map_map] at hr
  exact hr


private theorem positive_maps (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ht : G.IsAcyclic) (h : (diminishedSomborMatrix G).IsHermitian)
    (hen : ¬Irrational (diminishedSomborEnergy G)) (σ : K ≃ₐ[ℚ] K)
    (b₀ : K) (x : ℝ) (hx : 0 < x) (hb₀ : incl b₀ = x)
    (hxmem : ∃ i, h.eigenvalues i = x) :
    0 ≤ (incl (σ b₀)).re := by
  obtain ⟨b,hb,hperm⟩ := permuteTree G ht h σ
  obtain ⟨j,hj⟩ := hxmem
  let a := h.eigenvalues
  let w : Fin n → K := fun i => if a i < 0 then -b i else b i
  obtain ⟨z,hz⟩ := not_not.mp hen
  change (z : ℝ) = ∑ i, |a i| at hz
  have he : (∑ i, w i) = algebraMap ℚ K z := by
    apply (show Function.Injective incl from incl.injective)
    rw [map_sum,AlgHom.commutes]
    have hw (i : Fin n) : incl (w i) = (|a i| : ℝ) := by
      unfold w
      split
      next hneg => rw [map_neg,hb,show h.eigenvalues i = a i from rfl,abs_of_neg hneg,Complex.ofReal_neg]
      next h => rw [hb,abs_of_nonneg (le_of_not_gt h)]
    simp_rw [hw]
    simpa using congrArg Complex.ofReal hz.symm
  have hσ := congrArg σ he
  rw [map_sum,σ.commutes] at hσ
  have hval : (∑ i, (incl (σ (w i))).re) = ∑ i, |a i| := by
    rw [← Complex.re_sum,← map_sum,hσ,AlgHom.commutes,← hz]
    simp
  have hsum : (∑ i, |(incl (σ (b i))).re|) = ∑ i, |a i| := by
    have h' := congrArg (fun s : Multiset K => (s.map fun x => |(incl x).re|).sum) hperm
    simp only [Multiset.map_map,Function.comp_def,hb,Complex.ofReal_re] at h'
    exact h'
  by_contra! hneg
  have hs : (∑ i, (incl (σ (w i))).re) < ∑ i, |(incl (σ (b i))).re| := by
    apply Finset.sum_lt_sum
    · intro i _
      simp only [w]
      split
      · rw [map_neg,map_neg,Complex.neg_re]
        exact neg_le_abs _
      · exact le_abs_self _
    · refine ⟨j,Finset.mem_univ _,?_⟩
      have hbj : b j = b₀ := by
        apply (show Function.Injective incl from incl.injective)
        rw [hb,hj,hb₀]
      change a j = x at hj
      simp only [w,hj,hbj,not_lt.mpr hx.le,ite_false,abs_of_neg hneg]
      linarith
  exact lt_irrefl _ (hs.trans_eq (hsum.trans hval.symm))

variable {ι : Type} [Fintype ι]
private theorem roots_perm (s : ι → ℝ) (p : ℤ[X])
    (hp : p.map (algebraMap ℤ ℝ) = ∏ i, (X - C (s i ^ 2)))
    (σ : K ≃ₐ[ℚ] K) :
    ∃ b : ι → K, (∀ i, incl (b i) = (s i : ℂ)) ∧
      Multiset.map (fun i => σ (b i)^2) Finset.univ.val =
        Multiset.map (fun i => b i^2) Finset.univ.val := by
  have hc : p.map (algebraMap ℤ ℂ) = ∏ i, (X - C ((s i : ℂ)^2)) := by
    have he := congrArg (Polynomial.map Complex.ofRealHom) hp
    rw [Polynomial.map_map] at he
    have hcomm : Complex.ofRealHom.comp (algebraMap ℤ ℝ) = algebraMap ℤ ℂ :=
      by ext; simp
    rw [hcomm] at he
    simpa [Polynomial.map_prod] using he
  let f := p.map (algebraMap ℤ K)
  have he : f.map incl.toRingHom = ∏ i, (X - C ((s i : ℂ)^2)) := by
    unfold f
    rw [Polynomial.map_map]
    have hrs : incl.toRingHom.comp (algebraMap ℤ K) = algebraMap ℤ ℂ := by ext; simp
    rw [hrs,hc]
  have heq : (f.roots.map incl) =
      Multiset.map (fun i => (s i : ℂ)^2) Finset.univ.val := by
    have roots (g : ι → ℂ) : (∏ i, (X - C (g i))).roots = Multiset.map g Finset.univ.val := by
      rw [Polynomial.roots_prod _ _ (by simp [Finset.prod_ne_zero_iff,Polynomial.X_sub_C_ne_zero])]
      simp
    have hex27 := congrArg Polynomial.roots he
    rw [(IsAlgClosed.splits _).roots_map,roots] at hex27
    exact hex27
  have hm (i : ι) : ∃ z : K, incl z = (s i : ℂ) := by
    have hh : (s i : ℂ)^2 ∈ f.roots.map incl := by
      rw [heq]; exact Multiset.mem_map.mpr ⟨i,by simp,rfl⟩
    obtain ⟨z,_,hz⟩ := Multiset.mem_map.mp hh
    have hz' : (s i : ℂ) ∈ algebraicClosure ℚ ℂ := by
      apply mem_algebraicClosure_iff'.mpr
      apply IsIntegral.of_pow (by decide : 0 < 2)
      rw [← hz]
      exact mem_algebraicClosure_iff'.mp z.property
    exact ⟨⟨_,hz'⟩,rfl⟩
  choose b hb using hm
  have hr : f.roots = Multiset.map (fun i => b i^2) Finset.univ.val := by
    apply Multiset.map_injective (show Function.Injective incl from incl.injective)
    rw [heq]
    simp only [Multiset.map_map,Function.comp_def,map_pow,hb]
  have hσ : f.map σ.toAlgHom.toRingHom = f := by
    unfold f
    rw [Polynomial.map_map]
    have hrs : σ.toAlgHom.toRingHom.comp (algebraMap ℤ K) = algebraMap ℤ K := by ext; simp
    rw [hrs]
  refine ⟨b,hb,?_⟩
  have hr' := congrArg Polynomial.roots hσ
  rw [(IsAlgClosed.splits _).roots_map,hr,Multiset.map_map] at hr'
  simp only [Function.comp_def,map_pow] at hr'
  exact hr'

private theorem rational_fixed {r : K} (h : ∀ σ : K ≃ₐ[ℚ] K, σ r = r) :
    ∃ q : ℚ, incl r = q := by
  have hm : r ∈ (⊥ : IntermediateField ℚ K) := by
    by_contra hn
    obtain ⟨y,hy,hc⟩ := (notMem_iff_exists_ne_and_isConjRoot
      (Algebra.IsSeparable.isSeparable ℚ r) (IsAlgClosed.splits _)).mp hn
    obtain ⟨σ,hσ⟩ := hc.symm.exists_algEquiv
    exact hy ((h σ).symm.trans hσ)
  obtain ⟨q,hq⟩ := IntermediateField.mem_bot.mp hm
  exact ⟨q,by rw [← hq,AlgHom.commutes];simp⟩

private theorem transfer_sum (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ht : G.IsAcyclic) (h : (diminishedSomborMatrix G).IsHermitian)
    (hen : ¬Irrational (diminishedSomborEnergy G))
    (s : ι → ℝ) (hs : ∀ i, 0 < s i) (P : ℤ[X])
    (hf : P.map (algebraMap ℤ ℝ) = ∏ i, (X - C (s i^2)))
    (hmem : ∀ i, ∃ j, h.eigenvalues j = s i/(3*Real.sqrt 2)) :
    ∃ q : ℚ, (∑ i,s i) = (q:ℝ)*Real.sqrt 2 := by
  classical
  have hsqrt : (Real.sqrt 2 : ℂ) ∈ algebraicClosure ℚ ℂ := by
    apply mem_algebraicClosure_iff'.mpr
    apply IsIntegral.of_pow (by decide : 0 < 2)
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    simpa using (isIntegral_natCast (R:=ℚ) (B:=ℂ) 2)
  let r : K := ⟨_,hsqrt⟩
  have hr : incl r = (Real.sqrt 2 : ℂ) := rfl
  obtain ⟨b,hb,_⟩ := roots_perm s P hf (AlgEquiv.refl)
  let z : ι → K := fun i => b i/(3*r)
  have hz (i) : incl (z i) = (s i/(3*Real.sqrt 2):ℝ) := by
    rw [show z i=b i/(3*r) from rfl,map_div₀,map_mul,map_ofNat,hr,hb]
    push_cast
    rfl
  have hrr : r^2 = 2 := by
    apply (show Function.Injective incl from incl.injective)
    rw [map_pow,hr,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    rw [map_ofNat];simp
  have hfix (σ : K ≃ₐ[ℚ] K) : σ (∑ i,z i) = ∑ i,z i := by
    obtain ⟨b',hb',hperm⟩ := roots_perm s P hf σ
    have he : b' = b := by
      funext i
      exact incl.injective ((hb' i).trans (hb i).symm)
    rw [he] at hperm
    have hperm' : Multiset.map (fun i => (σ (z i))^2) Finset.univ.val =
        Multiset.map (fun i => z i^2) Finset.univ.val := by
      have he := congrArg (fun m : Multiset K => m.map (fun t => t/(3^2 * 2))) hperm
      simp only [Multiset.map_map,Function.comp_def] at he
      simpa only [z,←map_pow,div_pow,mul_pow,hrr,map_mul,map_div₀,map_ofNat] using he
    let take : K → ℝ := fun x => Real.sqrt (incl x).re
    have hfun (i : ι) : take ((z i)^2) = s i/(3*Real.sqrt 2) := by
      simp only [take,map_pow,hz,← Complex.ofReal_pow,Complex.ofReal_re]
      exact Real.sqrt_sq (by have := hs i; positivity)
    have heq (i) : incl (σ (z i)) = (take ((σ (z i))^2) : ℂ) := by
      have hm : (σ (z i))^2 ∈ Multiset.map (fun i => z i^2) Finset.univ.val := by
        rw [← hperm']
        exact Multiset.mem_map.mpr ⟨i,by simp,rfl⟩
      obtain ⟨j,_,hj⟩ := Multiset.mem_map.mp hm
      rw [← hj,hfun]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hj with hu|hu
      · rw [← hu,hz]
      have hpos := positive_maps G ht h hen σ _ _
        (show 0 < s i/(3*Real.sqrt 2) by have := hs i; positivity) (hz i) (hmem i)
      rw [show σ (z i) = -z j from (neg_eq_iff_eq_neg.mp hu.symm),map_neg,hz,
        Complex.neg_re,Complex.ofReal_re] at hpos
      exact False.elim ((not_lt_of_ge hpos) (neg_lt_zero.mpr (by have := hs j; positivity)))
    apply (show Function.Injective incl from incl.injective)
    rw [map_sum,map_sum,map_sum]
    simp_rw [heq,hz]
    have heq' := congrArg (fun m : Multiset K => (m.map take).sum) hperm'
    simp only [Multiset.map_map,Function.comp_def] at heq'
    simp_rw [hfun] at heq'
    change ∑ i,take ((σ (z i))^2) = ∑ i,s i/(3*Real.sqrt 2) at heq'
    simpa only [←Complex.ofReal_sum] using congrArg Complex.ofReal heq'
  obtain ⟨q,hq⟩ := rational_fixed hfix
  have hv : ∑ i,z i = (∑ i,b i)/(3*r) := by simp [z,Finset.sum_div]
  rw [hv,map_div₀,map_mul,map_ofNat,hr,map_sum] at hq
  simp only [hb,←Complex.ofReal_sum] at hq
  refine ⟨3*q,?_⟩
  apply Complex.ofReal_injective
  have hm := (div_eq_iff (by exact_mod_cast
    (show (3:ℝ)*Real.sqrt 2 ≠ 0 by positivity) : (3:ℂ)*(Real.sqrt 2:ℂ) ≠ 0)).mp hq
  rw [hm]
  push_cast
  ring
private theorem product_square_rational (s : ι → ℝ) (hs : ∀ i, 0 < s i) (p : ℤ[X])
    (hp : p.map (algebraMap ℤ ℝ) = ∏ i, (X - C (s i^2)))
    (he : ∃ q : ℚ, (∑ i,s i) = (q:ℝ)*Real.sqrt 2) :
    (∃ q : ℚ, (∏ i,s i) = (q:ℝ)) ∨
      (∃ q : ℚ, (∏ i,s i) = (q:ℝ)*Real.sqrt 2) := by
  classical
  obtain ⟨q,hq⟩ := he
  have hsqrt : (Real.sqrt 2 : ℂ) ∈ algebraicClosure ℚ ℂ := by
    apply mem_algebraicClosure_iff'.mpr
    apply IsIntegral.of_pow (by decide : 0 < 2)
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    simpa using (isIntegral_natCast (R:=ℚ) (B:=ℂ) 2)
  let r : K := ⟨_,hsqrt⟩
  have hr : incl r = (Real.sqrt 2 : ℂ) := rfl
  have hrr : r^2 = 2 := by
    apply (show Function.Injective incl from incl.injective)
    rw [map_pow,hr,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    rw [map_ofNat];simp
  have hr0 : r ≠ 0 := by
    intro h
    rw [h] at hrr
    norm_num at hrr
  let T : K := algebraMap ℚ K q
  obtain ⟨b,hb,_⟩ := roots_perm s p hp (AlgEquiv.refl)
  have hsum : (∑ i, b i) = T*r := by
    apply (show Function.Injective incl from incl.injective)
    rw [map_sum,map_mul,hr]
    simp [T,hb,← Complex.ofReal_sum,hq]
  have transfer (σ : K ≃ₐ[ℚ] K) :
      Multiset.map (fun i => σ (b i)^2) Finset.univ.val =
        Multiset.map (fun i => b i^2) Finset.univ.val := by
    obtain ⟨b',hb',h⟩ := roots_perm s p hp σ
    have eq : b' = b := funext fun i => incl.injective ((hb' i).trans (hb i).symm)
    simpa only [eq] using h
  have all (σ : K ≃ₐ[ℚ] K) :
      ∃ e : K, (e = 1 ∨ e = -1) ∧ σ r = e*r ∧
        σ (∏ i, b i) = e^(Fintype.card ι) * ∏ i,b i := by
    have sqr : (σ r)^2 = r^2 := by rw [← map_pow,hrr,map_ofNat]
    obtain ⟨e,he,her⟩ : ∃ e : K, (e = 1 ∨ e = -1) ∧ σ r = e*r := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp sqr with h|h
      · exact ⟨1,Or.inl rfl,by simpa using h⟩
      · exact ⟨-1,Or.inr rfl,by simpa using h⟩
    let c (i : ι) := incl (σ (b i))
    have hvalues : ∀ i, ∃ j, c i = (s j:ℂ) ∨ c i = -(s j:ℂ) := by
      intro i
      have hm : σ (b i)^2 ∈ Multiset.map (fun i => b i^2) Finset.univ.val := by
        rw [← transfer σ]
        exact Multiset.mem_map.mpr ⟨i,by simp,rfl⟩
      obtain ⟨j,_,hj⟩ := Multiset.mem_map.mp hm
      have hj' : c i ^2 = (s j:ℂ)^2 := by unfold c; rw [← map_pow,← hj,map_pow,hb]
      exact ⟨j,sq_eq_sq_iff_eq_or_eq_neg.mp hj'⟩
    have he' : incl e = (incl e).re := by rcases he with rfl|rfl <;> simp
    have hpos : ∑ i, (incl e).re * (c i).re = ∑ i, s i := by
      have h := congrArg σ hsum
      rw [map_sum,map_mul,show σ T = T from σ.commutes q,her] at h
      have h' := congrArg (fun z => (incl z).re) h
      simp only [map_sum,Complex.re_sum] at h'
      change (∑ i, (c i).re) = (incl (T*(e*r))).re at h'
      have hte : incl T = (q:ℂ) := by simp [T]
      rw [map_mul,map_mul,hte,hr,he'] at h'
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.ratCast_re,
        Complex.ratCast_im,mul_zero,sub_zero] at h'
      rw [← Finset.mul_sum,h',hq]
      rcases he with rfl|rfl <;> simp
    have hma : ∑ i, |(c i).re| = ∑ i, s i := by
      have heq := congrArg (fun m : Multiset K => (m.map fun z => Real.sqrt ((incl z).re)).sum)
        (transfer σ)
      simp only [Multiset.map_map,Function.comp_def,map_pow,hb] at heq
      have hf (i : ι) : Real.sqrt ((c i)^2).re = |(c i).re| := by
        obtain ⟨j,h|h⟩ := hvalues i <;> rw [h] <;> simp [← Complex.ofReal_pow,Real.sqrt_sq_eq_abs]
      have hg (i : ι) : Real.sqrt (((s i:ℝ):ℂ)^2).re = s i := by
        rw [← Complex.ofReal_pow,Complex.ofReal_re,Real.sqrt_sq (hs i).le]
      change (∑ i, Real.sqrt ((c i)^2).re) = ∑ i, Real.sqrt ((s i:ℂ)^2).re at heq
      simpa only [hf,hg] using heq
    have equal (i : ι) : (incl e).re * (c i).re = |(c i).re| := by
      have hv (i) : (incl e).re * (c i).re ≤ |(c i).re| := by
        rcases he with rfl|rfl
        · simpa using le_abs_self (c i).re
        · simpa using neg_le_abs (c i).re
      by_contra h
      have hlt := Finset.sum_lt_sum (fun j _ => hv j)
        ⟨i,Finset.mem_univ _,lt_of_le_of_ne (hv i) h⟩
      rw [hpos,hma] at hlt
      exact (lt_irrefl _ hlt)
    have hsqProducts : (∏ i, σ (b i))^2 = (∏ i,b i)^2 := by
      have hh := congrArg Multiset.prod (transfer σ)
      rw [← Finset.prod_pow,← Finset.prod_pow]
      exact hh
    have hAllPositive (i) : 0 < (incl e).re * (c i).re := by
      obtain ⟨j,h|h⟩ := hvalues i
      · rw [equal,h,Complex.ofReal_re,abs_of_pos (hs j)];exact hs j
      · rw [equal,h,Complex.neg_re,Complex.ofReal_re,abs_neg,abs_of_pos (hs j)];exact hs j
    have hC (i) : (incl (e*σ (b i))).im = 0 := by
      rw [map_mul,he']
      obtain ⟨j,h|h⟩ := hvalues i <;> rw [show incl (σ (b i)) = c i from rfl,h] <;> simp
    have hR (i) : 0 < (incl (e*σ (b i))).re := by
      rw [map_mul,he']
      simpa [c,Complex.mul_re] using hAllPositive i
    have hprod : 0 < (incl (∏ i,e*σ (b i))).re := by
      rw [map_prod]
      have hreal (i) : incl (e*σ (b i)) = ((incl (e*σ (b i))).re : ℂ) := by
        exact Complex.ext rfl (by rw [hC,Complex.ofReal_im])
      rw [Finset.prod_congr rfl (fun i _ => hreal i)]
      rw [← Complex.ofReal_prod,Complex.ofReal_re]
      exact Finset.prod_pos (fun i _ => hR i)
    have hprod' : 0 < (incl (∏ i,b i)).re := by
      rw [map_prod]
      simp_rw [hb]
      rw [← Complex.ofReal_prod,Complex.ofReal_re]
      exact Finset.prod_pos (fun i _ => hs i)
    have hp' : (∏ i,e*σ (b i))^2 = (∏ i,b i)^2 := by
      rw [← Finset.prod_pow]
      have hd (i) : (e*σ (b i))^2 = (σ (b i))^2 := by
        rcases he with rfl|rfl <;> simp
      simp_rw [hd]
      rwa [Finset.prod_pow]
    have hpeq : ∏ i,e*σ (b i) = ∏ i,b i := by
      refine (sq_eq_sq_iff_eq_or_eq_neg.mp hp').resolve_right ?_
      intro hh
      rw [hh,map_neg,Complex.neg_re] at hprod
      linarith
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,← map_prod] at hpeq
    refine ⟨e,he,her,?_⟩
    conv_rhs => rhs; rw [← hpeq]
    rw [← mul_assoc,← mul_pow]
    rcases he with rfl|rfl <;> simp
  have prod_incl : incl (∏ i,b i) = (∏ i,s i : ℝ) := by
    rw [map_prod]
    simp only [hb,Complex.ofReal_prod]
  cases Nat.even_or_odd (Fintype.card ι) with
  | inl h =>
    left
    have hfix (σ : K ≃ₐ[ℚ] K) : σ (∏ i,b i) = ∏ i,b i := by
      obtain ⟨e,he,_,hh⟩ := all σ
      rw [hh]
      rcases he with rfl|rfl
      · simp
      · rw [h.neg_one_pow,one_mul]
    obtain ⟨z,hz⟩ := rational_fixed hfix
    exact ⟨z,Complex.ofReal_injective (by simpa [prod_incl] using hz)⟩
  | inr h =>
    right
    have hfix (σ : K ≃ₐ[ℚ] K) : σ ((∏ i,b i)/r) = (∏ i,b i)/r := by
      obtain ⟨e,he,her,hh⟩ := all σ
      rw [map_div₀,her,hh]
      rcases he with rfl|rfl
      · simp
      · rw [h.neg_one_pow]; simp
    obtain ⟨z,hz⟩ := rational_fixed hfix
    rw [map_div₀,hr,prod_incl] at hz
    have hc := div_eq_iff (show (Real.sqrt 2 : ℂ) ≠ 0 by exact_mod_cast
      (show Real.sqrt 2 ≠ 0 by positivity)) |>.mp hz
    exact ⟨z,Complex.ofReal_injective (by simpa using hc)⟩
private theorem cast_integral {r : ℝ} {N : ℕ} (h : r^2 = N) (hr : ∃ q : ℚ, r = q) :
    ∃ z : ℤ, r = z := by
  obtain ⟨q,rfl⟩ := hr
  have hq : IsIntegral ℤ (q:ℝ) := by
    apply IsIntegral.of_pow (by decide : 0 < 2)
    rw [h]
    exact isIntegral_natCast _
  have hh : IsIntegral ℤ q := IsIntegral.tower_bot (algebraMap ℚ ℝ).injective (by simpa using hq)
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hh
  exact ⟨z,by rw [← hz]; simp⟩

private theorem nonsq (u : ℤ) (m a : ℕ) (ha : ¬ 5 ∣ a) :
    u^2 ≠ (a:ℤ)*(10*9^m) := by
  intro he
  have hp : Prime (5:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hn : ¬ (5:ℤ) ∣ (a:ℤ)*2*9^m := by
    intro h
    rcases hp.dvd_mul.mp h with h|h
    · rcases hp.dvd_mul.mp h with h|h
      · exact ha (by exact_mod_cast h)
      · omega
    exact (by decide : ¬(5:ℤ)∣9) (hp.dvd_of_dvd_pow h)
  have h' : u^2 = 5 * ((a:ℤ)*2*9^m) := by rw [he];ring
  have hd : (5:ℤ)∣u^2 := h'.symm ▸ dvd_mul_right _ _
  obtain ⟨w,hw⟩ := hp.dvd_of_dvd_pow hd
  apply hn
  refine ⟨w^2,?_⟩
  apply mul_left_cancel₀ (by decide : (5:ℤ) ≠ 0)
  rw [← h',hw]
  ring

theorem spectral_arms (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ht : G.IsAcyclic) (h : (diminishedSomborMatrix G).IsHermitian)
    {L : ℕ} (hL : 2 ≤ L)
    (hin : ∀ t : ℝ, (TwinPath.realBand L).charpoly.IsRoot t →
      ∃ j, h.eigenvalues j = t/(3*Real.sqrt 2)) :
    Irrational (diminishedSomborEnergy G) := by
  obtain ⟨m,s,hs,hf,ha,hp,_⟩ := TwinPath.splitTrace hL
  have he (i : Fin m) : ∃ j, h.eigenvalues j = s i/(3*Real.sqrt 2) := by
    apply hin
    rw [Polynomial.IsRoot.def,TwinPath.char_of_path,Polynomial.eval_mul,
      Polynomial.eval_comp,hf,Polynomial.eval_prod]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp),mul_zero]
  intro hq
  obtain ⟨q,hq⟩ := transfer_sum G ht h (not_not.mpr hq) s hs _ hf he
  rcases Nat.even_or_odd L with ⟨k,hk⟩|ho
  · obtain ⟨t,ht'⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k by omega)
    rw [show L = 2*t+2 by omega,TwinPath.even0,Finset.prod_pow] at hp
    rcases product_square_rational s hs _ hf ⟨q,hq⟩ with hr|⟨q',hr⟩
    · obtain ⟨z,hz⟩ := cast_integral hp hr
      rw [hz] at hp
      apply nonsq z t 1 (by decide)
      rw [Nat.cast_one,one_mul]
      exact_mod_cast hp
    · have hx : ((∏ i,s i)*Real.sqrt 2)^2 = ((2*(10*9^t):ℕ):ℝ) := by
        rw [mul_pow,hp,Real.sq_sqrt (by norm_num),mul_comm]
        push_cast
        rfl
      obtain ⟨z,hz⟩ := cast_integral hx ⟨2*q',by
        rw [hr,mul_assoc,←sq,Real.sq_sqrt (by norm_num)]
        push_cast
        ring⟩
      rw [hz] at hx
      apply nonsq z t 2 (by decide)
      exact_mod_cast hx
  · apply TwinPath.odd_arm hL ho
    refine ⟨2*q/3,?_⟩
    rw [← ha,hq]
    push_cast
    field_simp
#print axioms spectral_arms
end TwinTransfer
