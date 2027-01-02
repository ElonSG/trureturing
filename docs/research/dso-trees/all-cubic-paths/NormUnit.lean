import Hundred

namespace Hundred

def bad (c : ℤ) : Prop := c%8=3 ∨ c%8=5

theorem base (c : ℤ) (hc : bad c) (a b z : ℤ) (hz : z ≠ 0)
    (he : a^2-2*b^2=c*z^2) : False := by
  suffices h : ∀ n : ℕ, ∀ a b z : ℤ, z.natAbs=n → z≠0 →
      a^2-2*b^2=c*z^2 → False from h _ a b z rfl hz he
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b z ha hne he
    have hn : (a:ZMod 8)^2-2*(b:ZMod 8)^2=(c:ZMod 8)*(z:ZMod 8)^2 := by
      exact_mod_cast congrArg (fun x : ℤ => (x:ZMod 8)) he
    have hh : (c:ZMod 8)=3 ∨ (c:ZMod 8)=5 := by
      rcases hc with hc|hc
      · exact Or.inl ((ZMod.intCast_eq_intCast_iff' _ 3 8).mpr hc)
      · exact Or.inr ((ZMod.intCast_eq_intCast_iff' _ 5 8).mpr hc)
    have hsmall : ∀ u v w c : ZMod 8, (c=3 ∨ c=5) → u^2-2*v^2=c*w^2 →
        u.val%2=0 ∧ v.val%2=0 ∧ w.val%2=0 := by decide +kernel
    have ⟨hu,hv,hw⟩ := hsmall _ _ _ _ hh hn
    have h1 := ZMod.val_intCast (n:=8) a
    have h2 := ZMod.val_intCast (n:=8) b
    have h3 := ZMod.val_intCast (n:=8) z
    obtain ⟨a',h₁⟩ : ∃ x : ℤ, a = 2*x := ⟨a/2,by omega⟩
    obtain ⟨b',h₂⟩ : ∃ x : ℤ, b = 2*x := ⟨b/2,by omega⟩
    obtain ⟨z',h₃⟩ : ∃ x : ℤ, z = 2*x := ⟨z/2,by omega⟩
    rw [h₁,h₂,h₃] at he
    apply ih z'.natAbs (by omega) a' b' z' rfl (by omega)
    apply mul_left_cancel₀ (show (4:ℤ)≠0 by decide)
    linear_combination he

theorem descent (e : ℕ) (c : ℤ) (hc : bad c) (a b z : ℤ) (hz : z ≠ 0)
    (he : a^2-2*b^2=2^e*c*z^2) : False := by
  induction e generalizing a b c with
  | zero => exact base c hc a b z hz (by simpa using he)
  | succ e ih =>
    have hdvd : 2 ∣ a^2 := by
      rw [pow_succ] at he
      exact ⟨b^2+2^e*c*z^2, by linear_combination he⟩
    have hprime : Prime (2:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    obtain ⟨a',ha⟩ := hprime.dvd_of_dvd_pow hdvd
    apply ih (-c) (by unfold bad at *; omega) b a'
    rw [ha,pow_succ 2 e] at he
    apply mul_left_cancel₀ (show (2:ℤ)≠0 by decide)
    linear_combination -he

theorem no_norm (e : ℕ) (c : ℤ) (hc : bad c) (x y : ℚ)
    (he : x^2 - 2*y^2 = 2^e*c) : False := by
  have hx : x=(x.num:ℚ)/x.den := (Rat.num_div_den x).symm
  have hy : y=(y.num:ℚ)/y.den := (Rat.num_div_den y).symm
  rw [hx,hy] at he
  apply descent e c hc (x.num*y.den) (y.num*x.den) ((x.den:ℤ)*y.den) (by positivity)
  apply Int.cast_injective (α := ℚ)
  push_cast
  field_simp at he
  linear_combination he

end Hundred
#print axioms Hundred.no_norm
