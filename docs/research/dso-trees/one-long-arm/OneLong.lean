import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace OneLong

/-- The second matching coefficient must agree modulo four with the
square of any representative of the binary square root. -/
theorem second_coeff_mod_four (a0 a1 a2 b0 b1 c0 c1 c2 : ℤ)
    (h0 : a0 ≡ c0 [ZMOD 2]) (h1 : a1 ≡ c1 [ZMOD 2]) (h2 : a2 ≡ c2 [ZMOD 2]) :
    a1^2+2*a0*a2+4*b0*b1 ≡ c1^2+2*c0*c2 [ZMOD 4] := by
  obtain ⟨u,hu⟩ := Int.modEq_iff_dvd.mp h0
  obtain ⟨v,hv⟩ := Int.modEq_iff_dvd.mp h1
  obtain ⟨w,hw⟩ := Int.modEq_iff_dvd.mp h2
  apply Int.modEq_iff_dvd.mpr
  refine ⟨v*(a1+v)+u*(a2+2*w)+a0*w-b0*b1,?_⟩
  have H0 : c0 = a0+2*u := by omega
  have H1 : c1 = a1+2*v := by omega
  have H2 : c2 = a2+2*w := by omega
  rw [H0,H1,H2]
  ring

/-- The coefficient equations for a path with two matching terms have
no solution with these residues. -/
theorem two_terms (a b m₁ m₂ : ℤ) (h₁ : m₁ = 2*a+2*b^2) (h₂ : m₂ = a^2)
    (r₁ : m₁ % 8 = 4) (r₂ : m₂ % 16 = 0) : False := by
  have hs : (a:ZMod 16)^2 = 0 := by
    rw [←Int.cast_pow,←h₂,←ZMod.intCast_mod,show m₂ % (↑(16:ℕ):ℤ) = 0 from r₂]
    simp
  have hx : (m₁:ZMod 16)=4 ∨ (m₁:ZMod 16)=12 := by
    rw [←ZMod.intCast_mod]
    rcases (show m₁ % (↑(16:ℕ):ℤ) = 4 ∨ m₁ % (↑(16:ℕ):ℤ) = 12 by norm_num;omega) with h|h
    · left; rw [h]; decide +kernel
    · right; rw [h]; decide +kernel
  rw [h₁] at hx
  push_cast at hx
  exact (show ∀ a b : ZMod 16, a^2=0 → ¬(2*a+2*b^2=4 ∨ 2*a+2*b^2=12) by decide +kernel) _ _ hs hx

/-- The degree-three coefficient equations cannot have these residues. -/
theorem three_terms (a b c m₂ : ℤ) (h₂ : m₂=a^2+4*b*c) (hc : 4 ∣ c)
    (hm : m₂%16=8) : False := by
  obtain ⟨v,hv⟩ := hc
  have hs : ((a:ZMod 16)^2) = 8 := by
    have he : (m₂:ZMod 16) = 8 := by rw [←ZMod.intCast_mod,show m₂ % (↑(16:ℕ):ℤ) = 8 from hm];decide +kernel
    rw [h₂,hv] at he
    push_cast at he
    have hz : (4:ZMod 16)*b*(4*v)=0 := by
      calc
        _ = (4:ZMod 16)*4*(b*v) := by ring
        _ = 0 := by rw [show (4:ZMod 16)*4=0 by decide +kernel,zero_mul]
    rwa [hz,add_zero] at he
  exact (show ∀ x : ZMod 16, x^2≠8 by decide +kernel) _ hs


private def maximumThree (k : ℤ) : ℤ :=
  19*(18*(1+8*k)*((2+8*k)^2+1))*(1+2*k)^2 +
  10*(9*(1+4*k+8*k^2))*(3+8*k)^2

theorem three_vertex_residues (k : ℤ) (hk : k%4 ≠ 1) (a : ℤ)
    (h : a^2 = maximumThree k) : False := by
  let q := k/4
  have hv : k = k%4+4*q := by dsimp [q];omega
  have hh : maximumThree k ≡ maximumThree (k%4) [ZMOD 64] := by
    apply Int.modEq_iff_dvd.mpr
    rw [hv]
    rw [show (k%4+4*q)%4=k%4 by omega]
    let r := k%4
    change 64 ∣ maximumThree r - maximumThree (r+4*q)
    unfold maximumThree
    ring_nf
    repeat' apply dvd_add
    all_goals simp only [dvd_neg]
    all_goals apply dvd_mul_of_dvd_right; norm_num
  rw [←h] at hh
  have he : ((a:ZMod 64)^2) = (maximumThree (k%4):ZMod 64) := by
    rw [←Int.cast_pow,←ZMod.intCast_mod,←ZMod.intCast_mod (maximumThree (k%4))]
    exact congrArg (fun x : ℤ => (x:ZMod 64)) hh
  have hsq : ((a:ZMod 64)^2) = 24 ∨ ((a:ZMod 64)^2) = 48 := by
    rw [he]
    rcases (show k%4=0 ∨ k%4=2 ∨ k%4=3 by omega) with h0|h2|h3
    · rw [h0]; left; decide +kernel
    · rw [h2]; left; decide +kernel
    · rw [h3]; right; decide +kernel
  exact (show ∀ x : ZMod 64, ¬(x^2=24 ∨ x^2=48) by decide +kernel) _ hsq

#print axioms second_coeff_mod_four
#print axioms two_terms
#print axioms three_terms
#print axioms three_vertex_residues
end OneLong
