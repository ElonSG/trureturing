import Mathlib

namespace FiveNorm

theorem prime5 : Prime (5:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)

theorem square5 (a b : ℤ) (he : 5 ∣ a^2-2*b^2) : 5 ∣ a ∧ 5 ∣ b := by
  have hr : (a:ZMod 5)^2-2*(b:ZMod 5)^2=0 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr he
    push_cast at h
    exact h
  have h := (show ∀ a b : ZMod 5, a^2-2*b^2=0 → a=0 ∧ b=0 by decide) _ _ hr
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp h.1,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp h.2⟩

theorem desc (k : ℕ) (c : ℤ) (hc : ¬ 5 ∣ c) (a b z : ℤ) (hz : z ≠ 0)
    (he : a^2-2*b^2=5^(2*k+1)*c*z^2) : False := by
  induction k generalizing a b with
  | zero =>
    rw [show 2*0+1=1 by decide,pow_one] at he
    suffices h : ∀ n : ℕ, ∀ a b z : ℤ, z.natAbs=n → z ≠ 0 →
        a^2-2*b^2=5*c*z^2 → False from h _ a b z rfl hz he
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a b z hzn hz he
      obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := square5 a b (by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      rw [hx,hy] at he
      have hdiv : 5 ∣ c*z^2 := ⟨x^2-2*y^2,by
        apply mul_left_cancel₀ (show (5:ℤ) ≠ 0 by decide)
        linear_combination -he⟩
      obtain ⟨u,hu⟩ := prime5.dvd_of_dvd_pow ((prime5.dvd_or_dvd hdiv).resolve_left hc)
      rw [hu] at he
      apply ih u.natAbs (by omega) x y u rfl (by omega)
      apply mul_left_cancel₀ (show (25:ℤ) ≠ 0 by decide)
      linear_combination he
  | succ k ih =>
    obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := square5 a b (by
      rw [he,pow_succ]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
    rw [hx,hy,show 2*(k+1)+1=2*k+1+2 by omega,pow_add] at he
    apply ih x y
    apply mul_left_cancel₀ (show (25:ℤ) ≠ 0 by decide)
    linear_combination he

theorem no_norm (e : ℕ) (he : Odd e) (c : ℤ) (hc : ¬ 5 ∣ c) (x y : ℚ)
    (h : x^2-2*y^2=5^e*c) : False := by
  obtain ⟨k,hk⟩ := he
  rw [hk] at h
  have hx : x=(x.num:ℚ)/x.den := (Rat.num_div_den x).symm
  have hy : y=(y.num:ℚ)/y.den := (Rat.num_div_den y).symm
  rw [hx,hy] at h
  apply desc k c hc (x.num*y.den) (y.num*x.den) ((x.den:ℤ)*y.den) (by positivity)
  apply Int.cast_injective (α:=ℚ)
  push_cast
  field_simp at h
  linear_combination h

end FiveNorm
#print axioms FiveNorm.no_norm
