import FiveEval

namespace FiveLayer

variable {V I : Type} [Fintype V] [DecidableEq V]

theorem simple_valuation (H : Finset V) (b a : V → ℕ)
    (ends : Finset I → Finset V) (J : Finset I) (m : ℕ)
    (hall : ∀ v, (v ∈ H ↔ b v = 0) ∧ a v ≤ 3 ∧ (b v = 0 → a v = 0))
    (hcard : (ends J).card = 2*J.card)
    (hbound : J.card ≤ m+(ends J \ H).card)
    (hm : 2*m ≤ H.card) :
    3*H.card-2*m ≤ exponent b a ends J ∧
      (exponent b a ends J = 3*H.card-2*m ↔ ends J ⊆ H ∧ J.card = m) := by
  have hp : ∀ v, power (b v) (a v) = if v ∈ H then 3 else 0 := by
    intro v
    obtain ⟨h,h',h''⟩ := hall v
    unfold power
    split_ifs <;> grind
  have hsum : (∑ v ∈ Finset.univ \ ends J,power (b v) (a v)) = 3*(H \ ends J).card := by
    simp_rw [hp]
    rw [← Finset.sum_filter,Finset.sum_const]
    have he : (Finset.univ \ ends J).filter (fun v => v ∈ H) = H \ ends J := by
      ext v; simp [and_comm]
    rw [he,nsmul_eq_mul,mul_comm]; rfl
  have h₁ := Finset.card_sdiff_add_card_inter H (ends J)
  have h₂ := Finset.card_sdiff_add_card_inter (ends J) H
  rw [Finset.inter_comm (ends J) H] at h₂
  unfold exponent
  rw [hsum]
  refine ⟨by omega,?_⟩
  constructor
  · intro he
    have hs : (ends J \ H).card = 0 := by omega
    exact ⟨Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hs), by omega⟩
  · rintro ⟨hsub,hj⟩
    rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub,Finset.card_empty] at h₂
    omega

theorem simple_leading (H : Finset V) (b a : V → ℕ)
    (ends : Finset I → Finset V) (J : Finset I) (m : ℕ)
    (hall : ∀ v, (v ∈ H ↔ b v = 0) ∧ a v ≤ 3 ∧ (b v = 0 → a v = 0))
    (hs : ends J ⊆ H) (hj : J.card=m) :
    (leading b a ends J : ZMod 5) =
      (-1)^m * ∏ v ∈ Finset.univ \ H,(-13*(b v:ZMod 5)) := by
  unfold leading
  push_cast
  rw [hj,show (-576:ZMod 5) = -1 by decide]
  congr 1
  rw [← Finset.prod_sdiff (show Finset.univ \ H ⊆ Finset.univ \ ends J from
    fun v hv => Finset.mem_sdiff.mpr ⟨Finset.mem_univ v,
      fun he => (Finset.mem_sdiff.mp hv).2 (hs he)⟩)]
  have hu : ∀ v, (unit (b v) (a v):ZMod 5) =
      if v ∈ H then 1 else -13*(b v:ZMod 5) := by
    intro v
    obtain ⟨hb,ha,hz⟩ := hall v
    by_cases hv : v ∈ H
    · rw [ite_eq_left hv,hb.mp hv,hz (hb.mp hv)]
      decide
    · have hpos : 0 < b v := Nat.pos_of_ne_zero (mt hb.mpr hv)
      unfold unit
      rw [ite_eq_right hv,ite_eq_left hpos]
      push_cast
      rw [show (2000:ZMod 5)=0 by decide,show (208:ZMod 5)=13 by decide,
        show (225:ZMod 5)=0 by decide]
      ring
  rw [Finset.prod_eq_one (fun v hv => by
    have h := (Finset.mem_sdiff.mp hv).2
    have h' : v ∈ H := by by_contra hh; exact h (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v,hh⟩)
    rw [hu,ite_eq_left h']),one_mul]
  apply Finset.prod_congr rfl
  intro v hv
  rw [hu,ite_eq_right (Finset.mem_sdiff.mp hv).2]


theorem simple_case (H : Finset V) (b a : V → ℕ)
    (ends : Finset I → Finset V) (S : Finset (Finset I)) (m : ℕ)
    (hall : ∀ v, (v ∈ H ↔ b v = 0) ∧ a v ≤ 3 ∧ (b v = 0 → a v = 0))
    (hb : ∀ v, b v ≤ 3)
    (hcard : ∀ J ∈ S, (ends J).card = 2*J.card)
    (hbound : ∀ J ∈ S, J.card ≤ m+(ends J \ H).card)
    (hm : 2*m ≤ H.card)
    (hcount : ¬ (5:ℕ) ∣ (S.filter (fun J => ends J ⊆ H ∧ J.card = m)).card) :
    (∀ J ∈ S, 3*H.card-2*m ≤ exponent b a ends J) ∧
      ¬ 5 ∣ lowest b a ends S (3*H.card-2*m) := by
  classical
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hv := fun J hJ => simple_valuation H b a ends J m hall (hcard J hJ) (hbound J hJ) hm
  refine ⟨fun J hJ => (hv J hJ).1,?_⟩
  intro hbad
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr hbad
  let F := S.filter (fun J => ends J ⊆ H ∧ J.card = m)
  let B := (-1:ZMod 5)^m * ∏ v ∈ Finset.univ \ H,(-13*(b v:ZMod 5))
  have hc : (lowest b a ends S (3*H.card-2*m):ZMod 5) = (F.card:ZMod 5) * B := by
    unfold lowest
    rw [Int.cast_sum]; simp only [apply_ite,Int.cast_zero]; rw [← Finset.sum_filter]
    have hf : S.filter (fun J => exponent b a ends J = 3*H.card-2*m) = F := by
      ext J
      rw [Finset.mem_filter,Finset.mem_filter]
      exact and_congr_right (fun hJ => (hv J hJ).2)
    rw [hf]
    trans ∑ _J ∈ F, B
    · apply Finset.sum_congr rfl
      intro J hJ
      have hd := (Finset.mem_filter.mp hJ).2
      exact simple_leading H b a ends J m hall hd.1 hd.2
    · rw [Finset.sum_const,nsmul_eq_mul]
  have hb' : B ≠ 0 := by
    apply mul_ne_zero (pow_ne_zero _ (by decide))
    apply Finset.prod_ne_zero_iff.mpr
    intro v hv
    have hpos : 0 < b v := Nat.pos_of_ne_zero (mt (hall v).1.mpr (Finset.mem_sdiff.mp hv).2)
    exact mul_ne_zero (by decide)
      (mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_of_pos_of_lt hpos (by have := hb v; omega)))
  rw [hc] at h
  exact hcount ((ZMod.natCast_eq_zero_iff _ 5).mp ((mul_eq_zero.mp h).resolve_right hb'))

end FiveLayer
#print axioms FiveLayer.simple_case
