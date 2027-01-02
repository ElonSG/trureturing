import ForestBridge
import Mathlib.Algebra.Polynomial.Expand

namespace ForestTransfer
open Polynomial Matrix
open D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation
variable {ι : Type} [Fintype ι]

private theorem integer_of_rational {x : ℝ} (hx : IsIntegral ℤ x)
    (hq : ∃ q : ℚ, x = (q : ℝ)) : ∃ z : ℤ, x = z := by
  obtain ⟨z,hz⟩ := hx.mem_range_ratCast_iff.mp
    (show x ∈ Set.range (fun q : ℚ => (q:ℝ)) by
      obtain ⟨q,hq⟩ := hq
      exact ⟨q,hq.symm⟩)
  exact ⟨z,hz.symm⟩

private theorem int_sqrt_coeff {x : ℝ} (hx : IsIntegral ℤ x)
    (hq : ∃ q : ℚ, x = Real.sqrt 2 * (q:ℝ)) :
    ∃ z : ℤ, x = Real.sqrt 2 * (z:ℝ) := by
  obtain ⟨a,ha⟩ := hq
  have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hi : IsIntegral ℤ (Real.sqrt 2) := IsIntegral.of_pow (by decide : 0 < 2)
    (by rw [h2];simpa using isIntegral_intCast (R:=ℤ) (B:=ℝ) 2)
  obtain ⟨z,hz⟩ := integer_of_rational (hx.mul hi) ⟨2*a,by
    rw [ha];push_cast;linear_combination (a:ℝ)*h2⟩
  obtain ⟨w,hw⟩ := ForestParity.twice_square hx h2 ⟨a,ha⟩
  have hh : z^2 = 4*w := by
    apply Int.cast_injective (α:=ℝ)
    push_cast
    rw [←hz,mul_pow,h2,hw]
    ring
  have he : Even z := (Int.even_pow.mp (show Even (z^2) by rw [hh]; exact ⟨2*w,by ring⟩)).1
  obtain ⟨m,hm⟩ := he
  refine ⟨m,?_⟩
  apply mul_right_cancel₀ (show Real.sqrt 2 ≠ 0 by positivity)
  rw [hz,hm,Int.cast_add]
  rw [mul_comm (Real.sqrt 2) (m:ℝ),mul_assoc,←sq,h2]
  ring

private theorem integer_coefficients {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ht : G.IsAcyclic) (h : (diminishedSomborMatrix G).IsHermitian)
    (hen : ¬Irrational (diminishedSomborEnergy G))
    (s : ι → ℝ) (hs : ∀ i, 0 < s i) (P : ℤ[X]) (D : ℕ) (hD : 0 < D)
    (hp : P.Monic) (hf : P.map (algebraMap ℤ ℝ) = ∏ i, (X - C (s i^2)))
    (hmem : ∀ i, ∃ j, h.eigenvalues j = s i/((D:ℝ)*Real.sqrt 2)) :
    ∀ k : ℕ, ∃ z : ℤ, (Finset.univ.val.map s).esymm k =
      (if k%2=0 then (z:ℝ) else Real.sqrt 2 * (z:ℝ)) := by
  classical
  intro k
  have hi (i : ι) : IsIntegral ℤ (s i) := by
    refine ⟨P.comp (X^2), hp.comp (monic_X_pow _) (by simp),?_⟩
    rw [← Polynomial.eval_map,Polynomial.map_comp,Polynomial.map_pow,map_X,
      Polynomial.eval_comp,Polynomial.eval_pow,Polynomial.eval_X,hf,Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp
  have hu : IsIntegral ℤ ((Finset.univ.val.map s).esymm k) := by
    rw [Finset.esymm_map_val]
    apply IsIntegral.sum
    intro t _
    exact IsIntegral.prod _ (fun i _ => hi i)
  have hq := transfer_subsets G ht h hen s hs P D hD k hf hmem
  by_cases he : k%2=0
  · simp only [ite_eq_left he]
    obtain ⟨q,hq⟩ := hq
    obtain ⟨r,hr⟩ : ∃ r : ℕ, k = r*2 := ⟨k/2,by omega⟩
    let c := (D:ℝ)*Real.sqrt 2
    have hc : c ≠ 0 := by unfold c;positivity
    have hprod : (Finset.univ.val.map s).esymm k = c^k * (q:ℝ) := by
      rw [← hq,Finset.esymm_map_val, Finset.esymm_map_val,Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro t hmem
      have hc' : (∏ _i ∈ t,c) = c^k := by rw [Finset.prod_const, (Finset.mem_powersetCard.mp hmem).2]
      change (∏ i ∈ t,s i) = c^k * ∏ i ∈ t, s i / c
      rw [← hc',← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun i _ => by field_simp)
    apply integer_of_rational hu
    refine ⟨(D:ℚ)^k * 2^r * q,?_⟩
    push_cast
    rw [hprod,show c=(D:ℝ)*Real.sqrt 2 from rfl,mul_pow,hr,
      pow_mul (Real.sqrt 2),pow_right_comm (Real.sqrt 2) r 2,Real.sq_sqrt (by norm_num)]
  · simp only [ite_eq_right he]
    exact int_sqrt_coeff hu (scaled_rational hD (Nat.odd_iff.mpr (by omega)) s hq)


private lemma product_split (s : ι → ℝ) (z : ℕ → ℤ)
    (hz : ∀ k, (Finset.univ.val.map s).esymm k =
      (if k%2=0 then (z k:ℝ) else Real.sqrt 2 * (z k:ℝ))) :
    ∃ G H : ℤ[X],
    let m := Fintype.card ι
    let g := X^(m%2) * expand ℝ 2 (G.map (algebraMap ℤ ℝ))
    let h := C (Real.sqrt 2) * X^((m+1)%2) * expand ℝ 2 (H.map (algebraMap ℤ ℝ))
    (∏ i : ι, (X-C (s i))) = g-h ∧ (∏ i : ι, (X+C (s i))) = g+h := by
  let m := Fintype.card ι
  let u := Finset.range (m+1)
  let t (k : ℕ) := C (z k) * X ^ ((m-k)/2)
  let A := ∑ k ∈ u, if k%2=0 then t k else 0
  let B := ∑ k ∈ u, if k%2=0 then 0 else t k
  let g := X^(m%2) * expand ℝ 2 (A.map (algebraMap ℤ ℝ))
  let h := C (Real.sqrt 2) * X^((m+1)%2) * expand ℝ 2 (B.map (algebraMap ℤ ℝ))
  refine ⟨A,B,?_⟩
  let v := Finset.univ.val.map s
  have hv : v.card=m := by simp [v,m]
  have eq1 : (∏ i : ι, (X-C (s i))) = ∑ k ∈ u, (-1)^k * (C (v.esymm k) * X^(m-k)) := by
    have h := v.prod_X_sub_X_eq_sum_esymm
    rw [hv] at h
    simpa only [v,Multiset.map_map,Function.comp_def,Finset.prod_eq_multiset_prod] using h
  have eq2 : (∏ i : ι, (X+C (s i))) = ∑ k ∈ u, (C (v.esymm k) * X^(m-k)) := by
    have h := v.prod_X_add_C_eq_sum_esymm
    rw [hv] at h
    simpa only [v,Multiset.map_map,Function.comp_def,Finset.prod_eq_multiset_prod] using h
  have exp (k : ℕ) : expand ℝ 2 ((t k).map (algebraMap ℤ ℝ)) =
      C (z k:ℝ) * X^(2*((m-k)/2)) := by
    simp only [t,Polynomial.map_mul,Polynomial.map_pow,map_X,map_C,map_mul,map_pow,
      expand_X,expand_C,←pow_mul,algebraMap_int_eq,Int.coe_castRingHom]
  have eg : g = ∑ k ∈ u, if k%2=0 then C (v.esymm k) * X^(m-k) else 0 := by
    unfold g A
    rw [Polynomial.map_sum,map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    by_cases he : k%2=0
    · have he' : m-k = m%2 + 2*((m-k)/2) := by omega
      rw [ite_eq_left he,ite_eq_left he,exp,show v.esymm k = _ from hz k,ite_eq_left he]
      rw [mul_left_comm,← pow_add,←he']
    · simp [he]
  have eh : h = ∑ k ∈ u, if k%2=0 then 0 else C (v.esymm k) * X^(m-k) := by
    unfold h B
    rw [Polynomial.map_sum,map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    by_cases he : k%2=0
    · simp [he]
    · have he' : m-k = (m+1)%2 + 2*((m-k)/2) := by omega
      rw [ite_eq_right he,ite_eq_right he,exp,show v.esymm k = _ from hz k,ite_eq_right he,
        map_mul, mul_assoc, mul_left_comm (X^_), ← pow_add, ←he',mul_assoc]
  change _ = g-h ∧ _ = g+h
  rw [eg,eh,eq1,eq2,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  constructor <;> apply Finset.sum_congr rfl <;> intro k hk
  · by_cases he : k%2=0
    · simp [he,(Nat.even_iff.mpr he).neg_one_pow]
    · simp [he,(Nat.odd_iff.mpr (by omega : k%2=1)).neg_one_pow]
  · split <;> simp


/-- If the energy is rational then the reduced integral squared-root polynomial
is a norm form, with the two alternatives fixed by its degree. -/
theorem norm_form {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ht : G.IsAcyclic) (h : (diminishedSomborMatrix G).IsHermitian)
    (hen : ¬Irrational (diminishedSomborEnergy G))
    (D : ℕ) (hD : 0 < D) (P : ℤ[X]) (d : ℕ) (hp : P.Monic) (h0 : P.coeff 0 ≠ 0)
    (hc : (∏ i, (X - C ((D:ℝ) * Real.sqrt 2 * h.eigenvalues i))) =
      (X:ℝ[X])^d * (P.map (algebraMap ℤ ℝ)).comp (X^2)) :
    ∃ A B : ℤ[X], P = X^(P.natDegree%2) * A^2 - 2 * X^((P.natDegree+1)%2) * B^2 := by
  classical
  obtain ⟨s,hpos,hfactor,hm⟩ :=
    spectral_lift P hp h0 (fun i => (D:ℝ) * Real.sqrt 2 * h.eigenvalues i) d hc
  have hm' : ∀ i, ∃ j, h.eigenvalues j = s i / ((D:ℝ) * Real.sqrt 2) := by
    intro i
    obtain ⟨j,hj⟩ := hm i
    exact ⟨j,(eq_div_iff (by positivity)).mpr ((mul_comm _ _).trans hj)⟩
  choose z hz using integer_coefficients G ht h hen s hpos P D hD hp hfactor hm'
  obtain ⟨A,B,hminus,hplus⟩ := product_split s z hz
  refine ⟨A,B,?_⟩
  apply Polynomial.map_injective (algebraMap ℤ ℝ) (by simp [algebraMap_int_eq,Int.cast_injective])
  apply expand_injective (by decide : 0 < 2)
  have he : expand ℝ 2 (P.map (algebraMap ℤ ℝ)) =
      (∏ i, (X-C (s i))) * ∏ i, (X+C (s i)) := by
    rw [hfactor,map_prod,←Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro i _
    rw [map_sub,expand_X,expand_C,map_pow]
    ring
  rw [he,hminus,hplus,Fintype.card_fin]
  simp only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,
    map_X,map_sub,map_mul,map_pow,expand_X]
  have hs : (C (Real.sqrt 2) : ℝ[X]) ^ 2 = 2 := by
    rw [← map_pow,Real.sq_sqrt (by norm_num),map_ofNat]
  rw [show expand ℝ 2 ((2:ℤ[X]).map (algebraMap ℤ ℝ)) = 2 by simp;exact map_ofNat _ 2]
  rw [mul_comm (_ - _) (_ + _),←sq_sub_sq,mul_pow,mul_pow,mul_pow,hs]
  simp only [←pow_mul]
  ring

#print axioms norm_form
end ForestTransfer
