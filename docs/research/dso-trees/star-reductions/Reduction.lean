import ArmReduction

namespace SpiderThree
open Polynomial
open D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation

private theorem path_parity (k : ℕ) : (path k).comp (-X) = (-1)^k*path k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [path]
    | 1 => simp [path]
    | 2 => simp [path,sub_comp,pow_comp]
    | k+3 =>
      rw [path,sub_comp,mul_comp,mul_comp,X_comp,ih (k+2) (by omega),ih (k+1) (by omega)]
      rw [show (9:ℤ[X]).comp (-X) = 9 from C_comp]
      simp only [pow_succ]
      ring

private theorem matching_parity (a b c d : ℕ) :
    (matching a b c d).comp (-X) = (-1)^(a+b+c+d+9)*matching a b c d := by
  simp only [matching,sub_comp,add_comp,mul_comp,X_comp,path_parity,pow_add]
  rw [show (10:ℤ[X]).comp (-X) = 10 from C_comp]
  ring

private theorem coeff_neg (p : ℤ[X]) (i : ℕ) :
    (p.comp (-X)).coeff i = (-1)^i*p.coeff i := by
  let u := max p.natDegree i + 1
  have hp : p.natDegree < u := by omega
  have hi : i ∈ Finset.range u := Finset.mem_range.mpr (by omega)
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' hp]
  simp only [sum_comp,mul_comp,C_comp,pow_comp,X_comp,finsetSum_coeff]
  rw [Finset.sum_eq_single_of_mem i hi]
  · rw [neg_pow,← mul_assoc,show ((-1:ℤ[X])^i) = C ((-1:ℤ)^i) by simp,←map_mul,
      coeff_C_mul,coeff_X_pow,ite_eq_left rfl,mul_one,mul_comm]
  · intro j _ hj
    rw [neg_pow,← mul_assoc,show ((-1:ℤ[X])^j) = C ((-1:ℤ)^j) by simp,←map_mul,
      coeff_C_mul,coeff_X_pow,ite_eq_right (Ne.symm hj),mul_zero]

private theorem alternating {p : ℤ[X]} {k : ℕ} (h : p.comp (-X) = (-1)^k*p)
    {i : ℕ} (hi : p.coeff i ≠ 0) : i%2 = k%2 := by
  have he := congrArg (fun q : ℤ[X] => q.coeff i) h
  change (p.comp (-X)).coeff i = ((-1)^k*p).coeff i at he
  rw [coeff_neg,show ((-1:ℤ[X])^k) = C ((-1:ℤ)^k) by simp,coeff_C_mul] at he
  have hs := mul_right_cancel₀ hi he
  rcases Nat.even_or_odd i with hi' | hi' <;> rcases Nat.even_or_odd k with hk | hk
  · rw [Nat.even_iff.mp hi',Nat.even_iff.mp hk]
  · rw [hi'.neg_one_pow,hk.neg_one_pow] at hs
    norm_num at hs
  · rw [hi'.neg_one_pow,hk.neg_one_pow] at hs
    norm_num at hs
  · rw [Nat.odd_iff.mp hi',Nat.odd_iff.mp hk]

/-- A monic integral polynomial with a single parity of exponents admits
the required reduction, even when it has a zero root of arbitrary multiplicity. -/
theorem reduce_parity (p : ℤ[X]) (k : ℕ) (hm : p.Monic)
    (hk : p.comp (-X) = (-1)^k*p) :
    ∃ (P : ℤ[X]) (d : ℕ), P.Monic ∧ P.coeff 0 ≠ 0 ∧ X^d*P.comp (X^2) = p := by
  let d := p.natTrailingDegree
  have hd : p.coeff d ≠ 0 := mem_support_iff.mp (natTrailingDegree_mem_support_of_nonzero hm.ne_zero)
  obtain ⟨q,hq⟩ := X_pow_dvd_iff.mpr (show ∀ i < d, p.coeff i = 0 from
    fun _ hi => coeff_eq_zero_of_lt_natTrailingDegree hi)
  have hq0 : q.coeff 0 ≠ 0 := by
    rw [hq] at hd
    rwa [show ((X:ℤ[X])^d*q).coeff d = q.coeff 0 by simpa only [zero_add] using coeff_X_pow_mul q d 0] at hd
  have hq' : expand ℤ 2 (q.contract 2) = q := by
    ext i
    rw [coeff_expand (by decide : 0 < 2),coeff_contract (by decide : 2 ≠ 0)]
    split
    · rename_i hi
      rw [Nat.div_mul_cancel hi]
    · rename_i hi
      by_contra hn
      have hp : p.coeff (i+d) ≠ 0 := by rw [hq,coeff_X_pow_mul]; exact Ne.symm hn
      have ha := alternating hk hd
      have hb := alternating hk hp
      omega
  have hmon : q.Monic := Monic.of_mul_monic_left (monic_X_pow d) (hq ▸ hm)
  refine ⟨q.contract 2,d,?_,?_,?_⟩
  · rw [←hq',Monic,leadingCoeff_expand (by decide : 0 < 2)] at hmon
    exact hmon
  · rw [coeff_contract (by decide : 2 ≠ 0),zero_mul]
    exact hq0
  · rw [←expand_eq_comp_X_pow,hq',hq]

theorem irrational_of_matching {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ht : G.IsAcyclic) (h : (diminishedSomborMatrix G).IsHermitian)
    (i j : Fin n) (he : G.Adj i j) (hi : G.degree i = 4) (hj : G.degree j = 2)
    (a b c e : ℕ)
    (hc : (∏ v, (X - C (((6:ℕ):ℝ) / Real.sqrt 2 * h.eigenvalues v))) =
      (matching a b c e).map (algebraMap ℤ ℝ)) :
    Irrational (diminishedSomborEnergy G) := by
  have hM : ((matching a b c e).map (algebraMap ℤ ℝ)).Monic := by
    rw [←hc]
    exact monic_prod_X_sub_C _ _
  have hf : (matching a b c e).Monic := by
    have hne : (algebraMap ℤ ℝ) (matching a b c e).leadingCoeff ≠ 0 := by
      intro heq
      have hzero : (matching a b c e).leadingCoeff = 0 := by simpa using heq
      have hz := leadingCoeff_eq_zero.mp hzero
      rw [hz,Polynomial.map_zero] at hM
      exact hM.ne_zero rfl
    rw [Monic,leadingCoeff_map_of_leadingCoeff_ne_zero _ hne] at hM
    simpa [Monic] using hM
  obtain ⟨P,d,hp,h0,hm⟩ := reduce_parity _ _ hf (matching_parity a b c e)
  exact irrational_four_arms G ht h i j he hi hj a b c e P d hp h0 hm hc

#print axioms irrational_of_matching
end SpiderThree
