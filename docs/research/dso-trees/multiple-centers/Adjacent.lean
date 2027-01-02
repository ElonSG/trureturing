import BranchData

namespace CoreThree
open Polynomial

variable {V I : Type} [Fintype V] [DecidableEq V]

/-- Each summand is normalized by the number of marked vertices.
Only matchings supported on the marked subgraph can survive. -/
private theorem normalize_term (S T : Finset V) (J : Finset I)
    (a : V → ℤ) (w : I → ℤ) (u : V → ℤ) (r : I → ℤ)
    (ha : ∀ v, a v = (if v ∈ S then 3 else 1) * u v)
    (hw : ∀ e ∈ J, w e = 9 * r e)
    (hu : ∀ v, (u v : ZMod 3) = if v ∈ S then -1 else 1)
    (hcard : T.card = 2*J.card)
    (hr : T ⊆ S → ∀ e ∈ J, (r e : ZMod 3) = -1) :
    ∃ b : ℤ, (∏ v ∈ Finset.univ \ T, a v) * ∏ e ∈ J, w e = 3^S.card*b ∧
      (b : ZMod 3) = if T ⊆ S then (-1)^S.card * (-1)^J.card else 0 := by
  classical
  let k := (S \ T).card
  let e := k + 2*J.card - S.card
  let b := 3^e * ((∏ v ∈ Finset.univ \ T, u v) * ∏ i ∈ J, r i)
  have h₁ := Finset.card_sdiff_add_card_inter S T
  have h₂ := Finset.card_sdiff_add_card_inter T S
  rw [Finset.inter_comm T S] at h₂
  have hsum : S.card + e = k + 2*J.card := by unfold e k; omega
  have hprod : (∏ v ∈ Finset.univ \ T, a v) = 3^k * ∏ v ∈ Finset.univ \ T, u v := by
    simp_rw [ha, Finset.prod_mul_distrib]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    have hh : (Finset.univ \ T).filter (fun v => v ∈ S) = S \ T := by
      ext v; simp [and_comm]
    rw [hh]
  have hwprod : (∏ i ∈ J, w i) = 3^(2*J.card) * ∏ i ∈ J, r i := by
    rw [Finset.prod_congr rfl hw, Finset.prod_mul_distrib, Finset.prod_const, pow_mul]
    norm_num
  refine ⟨b, ?_, ?_⟩
  · dsimp [b]
    rw [hprod, hwprod, ← mul_assoc (3^S.card), ← pow_add, hsum, pow_add]
    ring
  · dsimp [b]
    push_cast
    by_cases h : T ⊆ S
    · have hdiff := Finset.card_sdiff_of_subset h
      have hzero : (T \ S).card = 0 := by rw [Finset.sdiff_eq_empty_iff_subset.mpr h]; simp
      have hke : k + 2*J.card = S.card := by unfold k; omega
      have he : e = 0 := by omega
      rw [ite_eq_left h,he,pow_zero,one_mul]
      simp_rw [hu]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      have hh : (Finset.univ \ T).filter (fun v => v ∈ S) = S \ T := by
        ext v; simp [and_comm]
      rw [hh, Finset.prod_congr rfl (hr h), Finset.prod_const]
      have hs : (-1 : ZMod 3)^k = (-1)^S.card := by
        rw [← hke, pow_add, pow_mul, show (-1 : ZMod 3)^2 = 1 by decide,one_pow,mul_one]
      rw [hs]
    · have hpos : 0 < (T \ S).card := Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr h)
      have he : e ≠ 0 := by unfold e k; omega
      rw [ite_eq_right h,show (3:ZMod 3)=0 by decide,zero_pow he,zero_mul]


theorem induced_matchings (S : Finset V) (M : Finset (Finset I)) (ends : Finset I → Finset V)
    (a : V → ℤ) (w : I → ℤ) (u : V → ℤ) (r : I → ℤ)
    (hodd : Odd S.card)
    (ha : ∀ v, a v = (if v ∈ S then 3 else 1) * u v)
    (hw : ∀ e, w e = 9 * r e)
    (hu : ∀ v, (u v : ZMod 3) = if v ∈ S then -1 else 1)
    (hcard : ∀ J ∈ M, (ends J).card = 2*J.card)
    (hr : ∀ J ∈ M, ends J ⊆ S → ∀ e ∈ J, (r e : ZMod 3) = -1)
    (htest : 1 + (∑ J ∈ M, if ends J ⊆ S then (-1:ZMod 3)^J.card else 0) ≠ 0) :
    ∃ k : ℕ, ∃ R : ℤ, (R%9 = 3 ∨ R%9 = 6) ∧
      (∏ v, a v) + (∑ J ∈ M, (∏ v ∈ Finset.univ \ ends J, a v) * ∏ e ∈ J,w e) =
        9^k*R := by
  have hz := normalize_term S ∅ ∅ a w u r ha (fun _ _ => hw _) hu (by simp)
    (fun _ e he => by simp at he)
  obtain ⟨b₀,h₀,h₀'⟩ := hz
  simp at h₀ h₀'
  have h := fun J hJ => normalize_term S (ends J) J a w u r ha (fun _ _ => hw _) hu
      (hcard J hJ) (hr J hJ)
  choose! b h₁ h₂ using h
  let c := b₀ + ∑ J ∈ M,b J
  have hc : (c:ZMod 3) ≠ 0 := by
    dsimp [c]
    rw [Int.cast_add,Int.cast_sum,h₀',Finset.sum_congr rfl h₂]
    have hmul : (-1 : ZMod 3)^S.card *
        (1 + ∑ J ∈ M, if ends J ⊆ S then (-1:ZMod 3)^J.card else 0) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by decide)) htest
    rw [mul_add, mul_one, Finset.mul_sum] at hmul
    simp_rw [mul_ite, mul_zero] at hmul
    exact hmul
  have hux27 : c%3 ≠ 0 := by
    intro hbad
    exact hc ((ZMod.intCast_zmod_eq_zero_iff_dvd c 3).mpr (Int.dvd_iff_emod_eq_zero.mpr hbad))
  obtain ⟨k, hk⟩ := hodd
  refine ⟨k,3*c,by omega,?_⟩
  rw [h₀,Finset.sum_congr rfl h₁,← Finset.mul_sum,← mul_add,hk,pow_succ,pow_mul]
  dsimp [c]
  ring

end CoreThree

#print axioms CoreThree.induced_matchings
