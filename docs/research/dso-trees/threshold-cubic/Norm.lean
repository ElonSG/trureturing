import Arm

namespace Threshold

theorem prime3 : Prime (3:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)

theorem square3 (a b : ℤ) (he : 3 ∣ a^2-2*b^2) : 3 ∣ a ∧ 3 ∣ b := by
  have hr : (a:ZMod 3)^2-2*(b:ZMod 3)^2=0 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr he
    push_cast at h
    exact h
  have h := (show ∀ a b : ZMod 3, a^2-2*b^2=0 → a=0 ∧ b=0 by decide) _ _ hr
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h.1,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h.2⟩

theorem desc (k : ℕ) (c : ℤ) (hc : ¬ 3 ∣ c) (a b z : ℤ) (hz : z ≠ 0)
    (he : a^2-2*b^2=3^(2*k+1)*c*z^2) : False := by
  induction k generalizing a b with
  | zero =>
    rw [show 2*0+1=1 by decide,pow_one] at he
    suffices h : ∀ n : ℕ, ∀ a b z : ℤ, z.natAbs=n → z ≠ 0 →
        a^2-2*b^2=3*c*z^2 → False from h _ a b z rfl hz he
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a b z hzn hz he
      obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := square3 a b (by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      rw [hx,hy] at he
      have hdiv : 3 ∣ c*z^2 := ⟨x^2-2*y^2,by
        apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
        linear_combination -he⟩
      obtain ⟨u,hu⟩ := prime3.dvd_of_dvd_pow ((prime3.dvd_or_dvd hdiv).resolve_left hc)
      rw [hu] at he
      apply ih u.natAbs (by omega) x y u rfl (by omega)
      apply mul_left_cancel₀ (show (9:ℤ) ≠ 0 by decide)
      linear_combination he
  | succ k ih =>
    obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := square3 a b (by
      rw [he,pow_succ]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
    rw [hx,hy,show 2*(k+1)+1=2*k+1+2 by omega,pow_add] at he
    apply ih x y
    apply mul_left_cancel₀ (show (9:ℤ) ≠ 0 by decide)
    linear_combination he

theorem no_norm (e : ℕ) (he : Odd e) (c : ℤ) (hc : ¬ 3 ∣ c) (x y : ℚ)
    (h : x^2-2*y^2=3^e*c) : False := by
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

theorem obstruction (j : ℕ) (pairs : List (ℕ × ℕ)) (single : List ℕ)
    (h : ∀ p ∈ pairs, p.1 < p.2)
    (ho : ((pairs.map (contributes j)).sum + (single.filter (fun l => decide (j+1 < l))).length)%2=1)
    (c d : ℤ) (hc : ¬ 3 ∣ c) (hd : ¬ 3 ∣ d) (x y : ℚ)
    (he : x^2-2*y^2=(3:ℚ)^(total j pairs single)*c/d) : False := by
  have hpar := parity j pairs single h
  have hod : Odd (total j pairs single) := by
    rw [Nat.odd_iff]
    exact hpar.trans ho
  have hd' : (d:ℚ) ≠ 0 := by
    have h0 : d ≠ 0 := by intro hz; exact hd (hz ▸ dvd_zero 3)
    exact_mod_cast h0
  apply no_norm (total j pairs single) hod (c*d)
    (fun he => (prime3.dvd_or_dvd he).elim hc hd) ((d:ℚ)*x) ((d:ℚ)*y)
  push_cast
  rw [show ((d:ℚ)*x)^2-2*((d:ℚ)*y)^2=d^2*(x^2-2*y^2) by ring,he]
  field_simp

end Threshold
#print axioms Threshold.obstruction
