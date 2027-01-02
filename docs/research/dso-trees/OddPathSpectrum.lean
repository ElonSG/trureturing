import Mathlib.RingTheory.Int.Basic
import PathSpectrum
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.Real.Irrational

set_option autoImplicit false
namespace PathSpectrum
open Polynomial
attribute [local instance] IsAlgClosure.isAlgClosed
private abbrev K := ↥(algebraicClosure ℚ ℂ)
private noncomputable abbrev incl := (algebraicClosure ℚ ℂ).val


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

private theorem impossible_mod5 (u : ℤ) (m a : ℕ) (ha : ¬ 5 ∣ a) :
    u^2 ≠ (a:ℤ) * (20*9^(m-2)*(5*m+4)) := by
  intro h
  have hcore : ¬ (5:ℤ) ∣ (a:ℤ)*4*9^(m-2)*(5*m+4) := by
    have hp : Prime (5:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    intro hdiv
    rcases hp.dvd_mul.mp hdiv with h₁|h₁
    · rcases hp.dvd_mul.mp h₁ with h₂|h₂
      · rcases hp.dvd_mul.mp h₂ with h₃|h₃
        · exact ha (by exact_mod_cast h₃)
        · omega
      · exact (by decide : ¬ (5:ℤ) ∣ 9) (hp.dvd_of_dvd_pow h₂)
    · omega
  have h' : u^2 = 5 * ((a:ℤ)*4*9^(m-2)*(5*m+4)) := by rw [h];ring
  have hp : Prime (5:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hh : (5:ℤ) ∣ u^2 := h'.symm ▸ dvd_mul_right _ _
  obtain ⟨w,hw⟩ := hp.dvd_of_dvd_pow hh
  have hn : (a:ℤ)*4*9^(m-2)*(5*m+4) = 5*(w^2) := by
    apply mul_left_cancel₀ (show (5:ℤ) ≠ 0 by norm_num)
    rw [← h',hw]
    ring
  exact hcore (hn ▸ dvd_mul_right _ _)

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

theorem odd_square_product (s : ι → ℝ) (hs : ∀ i, 0 < s i)
    (hp : ∃ p : ℤ[X], p.Monic ∧ p.map (algebraMap ℤ ℝ) = ∏ i, (X - C (s i^2)))
    (ho : ∃ m : ℕ, (∏ i, s i^2) = ((20*9^(m-2)*(5*m+4) : ℕ) : ℝ)) :
    Irrational ((2*∑ i,s i)/(3*Real.sqrt 2)) := by
  rintro ⟨q,hq⟩
  have he : (∑ i,s i) = ((3*q/2:ℚ):ℝ)*Real.sqrt 2 := by
    have h := (div_eq_iff (by positivity : (3:ℝ)*Real.sqrt 2 ≠ 0)).mp hq.symm
    push_cast
    linarith
  obtain ⟨p,_,hf⟩ := hp
  obtain ⟨m,hm⟩ := ho
  rw [Finset.prod_pow] at hm
  rcases product_square_rational s hs p hf ⟨_,he⟩ with hh|⟨q',hq'⟩
  · obtain ⟨z,hz⟩ := cast_integral hm hh
    rw [hz] at hm
    have eq : z^2 = (1:ℤ) * (20*9^(m-2)*(5*(m:ℤ)+4)) := by rw [one_mul]; exact_mod_cast hm
    exact impossible_mod5 z m 1 (by decide) eq
  · have hh : ((∏ i,s i)*Real.sqrt 2)^2 = ((2*(20*9^(m-2)*(5*m+4)):ℕ):ℝ) := by
      rw [mul_pow,hm,Real.sq_sqrt (by norm_num),mul_comm];push_cast;rfl
    have hq'' : (∏ i,s i) * Real.sqrt 2 = ((q'*2:ℚ):ℝ) := by
      rw [hq',mul_assoc,← pow_two,Real.sq_sqrt (by norm_num)]
      push_cast
      rfl
    obtain ⟨z,hz⟩ := cast_integral hh ⟨_,hq''⟩
    rw [hz] at hh
    have eq : z^2 = (2:ℤ) * (20*9^(m-2)*(5*(m:ℤ)+4)) := by exact_mod_cast hh
    exact impossible_mod5 z m 2 (by decide) eq

#print axioms odd_square_product
end PathSpectrum
