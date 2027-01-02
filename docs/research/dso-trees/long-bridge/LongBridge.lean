import Mathlib.Tactic

namespace LongBridge

/-- Opposite-parity valuation terms have no effect on the coefficient
of index two above the primitive factor after reduction modulo four. -/
theorem lift_second (a b c u v p q r : ℤ)
    (ha : a ≡ p [ZMOD 2]) (hb : b ≡ q [ZMOD 2]) (hc : c ≡ r [ZMOD 2]) :
    b^2+2*a*c+4*u*v ≡ q^2+2*p*r [ZMOD 4] := by
  obtain ⟨x,hx⟩ := Int.modEq_iff_dvd.mp ha
  obtain ⟨y,hy⟩ := Int.modEq_iff_dvd.mp hb
  obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp hc
  apply Int.modEq_iff_dvd.mpr
  refine ⟨y*(b+y)+x*(c+2*z)+a*z-u*v,?_⟩
  rw [show p=a+2*x by omega,show q=b+2*y by omega,show r=c+2*z by omega]
  ring

/-- In the middle-vertex decomposition the first correction to the
quadratic coefficient cannot disappear modulo four. -/
theorem middle_correction (k : ℕ) (hk : 2 ≤ k) :
    (2*((k-1)+(k-2)))%4=2 := by omega

/-- A unit factor in a square lift is fixed modulo four by the
coefficient at the lowest nonzero exponent. -/
theorem fixed_unit (a u : ℤ) (ha : a%2=1) (h : u*a^2 ≡ 1 [ZMOD 4]) :
    u ≡ 1 [ZMOD 4] := by
  have hs : a^2 ≡ 1 [ZMOD 4] := by
    apply Int.modEq_iff_dvd.mpr
    let b := a/2
    rw [show a = 2*b+1 by dsimp [b];omega]
    exact ⟨-b*(b+1),by ring⟩
  have h' := hs.mul_left u
  rw [mul_one] at h'
  exact h'.symm.trans h

#print axioms lift_second
#print axioms middle_correction
#print axioms fixed_unit
end LongBridge
