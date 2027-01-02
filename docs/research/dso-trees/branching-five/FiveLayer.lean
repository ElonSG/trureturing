import FiveNorm

namespace FiveLayer

variable {V I : Type} [Fintype V] [DecidableEq V]

def power (b a : ℕ) : ℕ := if 0 < b then 0 else if 0 < a then 2 else 3

def unit (b a : ℕ) : ℤ :=
  if 0 < b then 2000-208*(b:ℤ)-225*(a:ℤ) else if 0 < a then 80-9*(a:ℤ) else 16

def diag (b a : ℕ) : ℤ := 2000-208*(b:ℤ)-225*(a:ℤ)

theorem diag_factor (b a : ℕ) : diag b a = 5^(power b a)*unit b a := by
  unfold diag power unit
  split_ifs <;> push_cast <;> omega

theorem unit_mod (b a : ℕ) (hb : b ≤ 3) (ha : a ≤ 3) :
    (unit b a:ZMod 5) = (if 0 < b then -13*(b:ZMod 5) else if 0 < a then a else 1) ∧
      (unit b a:ZMod 5) ≠ 0 := by
  interval_cases b <;> interval_cases a <;> decide

def exponent (b a : V → ℕ) (ends : Finset I → Finset V) (J : Finset I) : ℕ :=
  4*J.card + ∑ v ∈ Finset.univ \ ends J,power (b v) (a v)

def leading (b a : V → ℕ) (ends : Finset I → Finset V) (J : Finset I) : ℤ :=
  (-576)^J.card * ∏ v ∈ Finset.univ \ ends J,unit (b v) (a v)

def term (b a : V → ℕ) (ends : Finset I → Finset V) (J : Finset I) : ℤ :=
  (-360000)^J.card * ∏ v ∈ Finset.univ \ ends J,diag (b v) (a v)

theorem term_factor (b a : V → ℕ) (ends : Finset I → Finset V) (J : Finset I) :
    term b a ends J = 5^(exponent b a ends J)*leading b a ends J := by
  unfold term exponent leading
  simp_rw [diag_factor,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
    pow_add,pow_mul,show (-360000:ℤ) = 5^4*(-576) by decide,mul_pow]
  ring

def lowest (b a : V → ℕ) (ends : Finset I → Finset V) (S : Finset (Finset I)) (e : ℕ) : ℤ :=
  ∑ J ∈ S, if exponent b a ends J = e then leading b a ends J else 0

theorem minimum (b a : V → ℕ) (ends : Finset I → Finset V) (S : Finset (Finset I)) (e : ℕ)
    (h : ∀ J ∈ S, e ≤ exponent b a ends J) (hl : ¬ 5 ∣ lowest b a ends S e) :
    ∃ c : ℤ, ¬ 5 ∣ c ∧ (∑ J ∈ S, term b a ends J) = 5^e*c := by
  let c := ∑ J ∈ S, 5^(exponent b a ends J-e)*leading b a ends J
  have hc : (c:ZMod 5) = (lowest b a ends S e:ZMod 5) := by
    unfold c lowest
    rw [Int.cast_sum,Int.cast_sum]
    apply Finset.sum_congr rfl
    intro J hJ
    by_cases hj : exponent b a ends J = e
    · simp [hj]
    · have hp := h J hJ
      rw [ite_eq_right hj]
      push_cast
      rw [show (5:ZMod 5)=0 by decide,zero_pow (show exponent b a ends J-e≠0 by omega),zero_mul]
  refine ⟨c,?_,?_⟩
  · intro hd
    apply hl
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
      (hc.symm.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr hd))
  · unfold c
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro J hJ
    rw [term_factor,←mul_assoc,←pow_add,Nat.add_sub_of_le (h J hJ)]

end FiveLayer
#print axioms FiveLayer.minimum
