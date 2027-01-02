import Mathlib

namespace NoLeafCancellation

/-- The first Gauss correction is the zero rational function precisely
when the three coefficients of its partial fractions vanish. -/
theorem partialFractions (a b c : ZMod 5) (h : ∀ u : ZMod 5, u ≠ 0 → u ≠ 1 →
    a*u*(u-1)+b*(u-1)+c*u = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  revert a b c
  decide +kernel

/-- The unit recurrence is two-periodic over the residue field. -/
theorem modFiveArmRatios (u : ZMod 5) (hu : u ≠ 0) :
    u*((-2 : ZMod 5)⁻¹) = 2*u ∧
    u*((-9 : ZMod 5)*(2*u))⁻¹ = 3 ∧
    u*((-9 : ZMod 5)*3)⁻¹ = 2*u := by
  revert u
  decide +kernel

theorem partialWeights (u : ZMod 5) (hu : u ≠ 0) (hu' : u ≠ 1) :
    ((2:ZMod 5)*(3*u⁻¹) = u⁻¹) ∧
    ((1:ZMod 5)*u⁻¹ = u⁻¹) ∧
    ((3:ZMod 5)*u⁻¹*2 = u⁻¹) ∧
    ((4:ZMod 5)*u⁻¹*4 = u⁻¹) ∧
    ((3:ZMod 5)*(u-1)⁻¹ * (2*(u-1)*u⁻¹) = u⁻¹) := by
  revert u
  decide +kernel

end NoLeafCancellation
#print axioms NoLeafCancellation.partialFractions
