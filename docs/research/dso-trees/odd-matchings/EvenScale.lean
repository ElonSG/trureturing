import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace ForestParity

private lemma square_mod_four_of_odd (d : ℕ) (hd : d % 2 = 1) : d ^ 2 % 4 = 1 := by
  have hh : d % 4 = 1 ∨ d % 4 = 3 := by omega
  rcases hh with hh | hh <;> simp [pow_two, Nat.mul_mod d d 4, hh]

private lemma square_mod_two (d : ℕ) : d ^ 2 % 2 = d % 2 := by
  have hh : d % 2 = 0 ∨ d % 2 = 1 := by omega
  rcases hh with hh | hh <;> simp [pow_two, Nat.mul_mod d d 2, hh]

private lemma even_scale_coprime {D a b q : ℕ} (hab : a.Coprime b)
    (h : D ^ 2 * (a ^ 2 + b ^ 2) = 2 * (a + b) ^ 2 * q) : 2 ∣ D := by
  by_contra! hnot
  have hD : D % 2 = 1 := by omega
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · have hh : 2 ∣ a.gcd b := Nat.dvd_gcd (by omega) (by omega)
    rw [hab.gcd_eq_one] at hh
    omega
  · have hh := congrArg (· % 2) h
    rw [Nat.mul_mod (D ^ 2) _ 2, Nat.add_mod (a ^ 2) (b ^ 2) 2,
      square_mod_two, square_mod_two, square_mod_two, hD, ha, hb] at hh
    norm_num [Nat.mul_mod (2 * _) q 2, Nat.mul_mod 2 _ 2] at hh
  · have hh := congrArg (· % 2) h
    rw [Nat.mul_mod (D ^ 2) _ 2, Nat.add_mod (a ^ 2) (b ^ 2) 2,
      square_mod_two, square_mod_two, square_mod_two, hD, ha, hb] at hh
    norm_num [Nat.mul_mod (2 * _) q 2, Nat.mul_mod 2 _ 2] at hh
  · have hs : (a + b) % 2 = 0 := by omega
    have hsq : (a + b) ^ 2 % 2 = 0 := (square_mod_two _).trans hs
    have hr : 4 ∣ 2 * (a + b) ^ 2 * q := by
      obtain ⟨k,hk⟩ : 2 ∣ (a + b) ^ 2 := by omega
      exact ⟨k*q,by rw [hk]; ring⟩
    have hh := congrArg (· % 4) h
    rw [Nat.mul_mod (D ^ 2) _ 4, Nat.add_mod (a ^ 2) (b ^ 2) 4,
      square_mod_four_of_odd D hD, square_mod_four_of_odd a ha,
      square_mod_four_of_odd b hb, Nat.mod_eq_zero_of_dvd hr] at hh
    norm_num at hh

/-- A single nonzero pair of endpoint degrees forces every integral
normalization at scale D / sqrt two to have even D. -/
theorem even_scale {D a b q : ℕ} (ha : 0 < a)
    (h : D ^ 2 * (a ^ 2 + b ^ 2) = 2 * (a + b) ^ 2 * q) : 2 ∣ D := by
  let g := a.gcd b
  have hg : 0 < g := Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left ha.ne')
  have hcop : (a/g).Coprime (b/g) := Nat.coprime_div_gcd_div_gcd hg
  have ha' : a / g * g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hb' : b / g * g = b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  apply even_scale_coprime hcop
  apply Nat.eq_of_mul_eq_mul_right (show 0 < g ^ 2 from Nat.pow_pos hg)
  calc
    (D ^ 2 * ((a/g) ^ 2 + (b/g) ^ 2)) * g ^ 2 =
        D ^ 2 * (((a/g)*g) ^ 2 + ((b/g)*g) ^ 2) := by ring
    _ = 2 * (((a/g)*g) + ((b/g)*g)) ^ 2 * q := by rw [ha', hb', h]
    _ = (2 * (a/g + b/g) ^ 2 * q) * g ^ 2 := by ring

#print axioms even_scale
end ForestParity
