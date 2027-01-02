/- Adapted from TwinTransfer.ArmTransfer through the positive Galois action.
The new argument transports every elementary symmetric sum at an arbitrary scale. -/
import ForestParity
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
namespace ForestTransfer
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

theorem transfer_subsets (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ht : G.IsAcyclic) (h : (diminishedSomborMatrix G).IsHermitian)
    (hen : ¬Irrational (diminishedSomborEnergy G))
    (s : ι → ℝ) (hs : ∀ i, 0 < s i) (P : ℤ[X]) (D : ℕ) (hD : 0 < D) (k : ℕ)
    (hf : P.map (algebraMap ℤ ℝ) = ∏ i, (X - C (s i^2)))
    (hmem : ∀ i, ∃ j, h.eigenvalues j = s i/((D:ℝ)*Real.sqrt 2)) :
    ∃ q : ℚ, (Finset.univ.val.map (fun i => s i/((D:ℝ)*Real.sqrt 2))).esymm k = (q:ℝ) := by
  classical
  have hsqrt : (Real.sqrt 2 : ℂ) ∈ algebraicClosure ℚ ℂ := by
    apply mem_algebraicClosure_iff'.mpr
    apply IsIntegral.of_pow (by decide : 0 < 2)
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    simpa using (isIntegral_natCast (R:=ℚ) (B:=ℂ) 2)
  let r : K := ⟨_,hsqrt⟩
  have hr : incl r = (Real.sqrt 2 : ℂ) := rfl
  obtain ⟨b,hb,_⟩ := roots_perm s P hf (AlgEquiv.refl)
  let z : ι → K := fun i => b i/((D:K)*r)
  have hz (i) : incl (z i) = (s i/((D:ℝ)*Real.sqrt 2):ℝ) := by
    rw [show z i=b i/((D:K)*r) from rfl,map_div₀,map_mul,map_natCast,hr,hb]
    push_cast
    rfl
  have hrr : r^2 = 2 := by
    apply (show Function.Injective incl from incl.injective)
    rw [map_pow,hr,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    rw [map_ofNat];simp
  have hfix (σ : K ≃ₐ[ℚ] K) : σ ((Finset.univ.val.map z).esymm k) = (Finset.univ.val.map z).esymm k := by
    obtain ⟨b',hb',hperm⟩ := roots_perm s P hf σ
    have he : b' = b := by
      funext i
      exact incl.injective ((hb' i).trans (hb i).symm)
    rw [he] at hperm
    have hperm' : Multiset.map (fun i => (σ (z i))^2) Finset.univ.val =
        Multiset.map (fun i => z i^2) Finset.univ.val := by
      have he := congrArg (fun m : Multiset K => m.map (fun t => t/((D:K)^2 * 2))) hperm
      simp only [Multiset.map_map,Function.comp_def] at he
      simpa only [z,←map_pow,div_pow,mul_pow,hrr,map_mul,map_div₀,map_ofNat,map_natCast] using he
    let take : K → ℝ := fun x => Real.sqrt (incl x).re
    have hfun (i : ι) : take ((z i)^2) = s i/((D:ℝ)*Real.sqrt 2) := by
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
        (show 0 < s i/((D:ℝ)*Real.sqrt 2) by have := hs i; positivity) (hz i) (hmem i)
      rw [show σ (z i) = -z j from (neg_eq_iff_eq_neg.mp hu.symm),map_neg,hz,
        Complex.neg_re,Complex.ofReal_re] at hpos
      exact False.elim ((not_lt_of_ge hpos) (neg_lt_zero.mpr (by have := hs j; positivity)))
    apply (show Function.Injective incl from incl.injective)
    have heq' := congrArg (fun m : Multiset K => (m.map take).esymm k) hperm'
    simp only [Multiset.map_map,Function.comp_def] at heq'
    simp_rw [hfun] at heq'
    change (Finset.univ.val.map fun i => take ((σ (z i))^2)).esymm k =
      (Finset.univ.val.map fun i => s i/((D:ℝ)*Real.sqrt 2)).esymm k at heq'
    rw [Finset.esymm_map_val,map_sum,map_sum,map_sum]
    simp only [map_prod,heq,hz]
    rw [Finset.esymm_map_val,Finset.esymm_map_val] at heq'
    simpa only [←Complex.ofReal_prod,←Complex.ofReal_sum] using congrArg Complex.ofReal heq'
  obtain ⟨q,hq⟩ := rational_fixed hfix
  refine ⟨q, Complex.ofReal_injective ?_⟩
  rw [Finset.esymm_map_val,map_sum] at hq
  rw [Finset.esymm_map_val]
  simpa only [map_prod,hz,Complex.ofReal_prod,Complex.ofReal_sum,Complex.ofReal_ratCast] using hq
end ForestTransfer
