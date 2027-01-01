import Mathlib

namespace RationalDyckStatistics

def height (a b h u d : ℤ) : ℤ := h + a * u - b * d

/-- Pair endpoints in the balanced initial part of the short-rise construction. -/
theorem shortRise_pairs
    {a b h u d k : ℤ} (hb : 0 ≤ b) (hh : 0 ≤ h)
    (hud : u ≤ d) (hk : 0 ≤ k) (hku : k ≤ u)
    (hend : 0 ≤ height a b h u d) :
    0 ≤ height a b h k k := by
  unfold height at *
  by_cases hab : b ≤ a
  · nlinarith only [hh, mul_nonneg hk (sub_nonneg.mpr hab)]
  · have hab' : a ≤ b := le_of_not_ge hab
    nlinarith only [hend, mul_nonneg hb (sub_nonneg.mpr hud),
      mul_nonneg (sub_nonneg.mpr hku) (sub_nonneg.mpr hab')]

/-- Pair endpoints after the initial long ascent in the short-fall construction. -/
theorem shortFall_pairs
    {a b h u d k : ℤ} (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hdu : d ≤ u) (hk : 1 ≤ k) (hkd : k ≤ d)
    (hend : 0 ≤ height a b h u d) :
    0 ≤ height a b h (u - d + k) k := by
  unfold height at *
  by_cases hab : b ≤ a
  · nlinarith only [hh, mul_nonneg ha (sub_nonneg.mpr hdu),
      mul_nonneg (by omega : 0 ≤ k) (sub_nonneg.mpr hab)]
  · nlinarith only [hend, mul_nonneg (sub_nonneg.mpr hkd) (sub_nonneg.mpr (le_of_not_ge hab))]

theorem ascent_preserves_height {a b h u d s : ℤ}
    (ha : 0 ≤ a) (hus : u ≤ s) (hstart : 0 ≤ height a b h u d) :
    0 ≤ height a b h s d := by
  unfold height at *
  nlinarith only [hstart, mul_nonneg ha (sub_nonneg.mpr hus)]

theorem descent_preserves_height_above_endpoint {a b h u d t : ℤ}
    (hb : 0 ≤ b) (hdt : d ≤ t) (hend : 0 ≤ height a b h u t) :
    0 ≤ height a b h u d := by
  unfold height at *
  nlinarith only [hend, mul_nonneg hb (sub_nonneg.mpr hdt)]

def valleyAllowed (a b h U D s t : ℕ) : Prop :=
  1 ≤ s ∧ s < U ∧ 1 ≤ t ∧ t < D ∧ b * t ≤ h + a * s

noncomputable def earliestRises (a b h : ℕ) (hex : ∃ s : ℕ, 1 ≤ s ∧ b ≤ h + a * s) : ℕ :=
  Nat.find hex

theorem earliestRises_exists {a b h U D u d : ℕ}
    (huv : valleyAllowed a b h U D u d) :
    ∃ s : ℕ, 1 ≤ s ∧ b ≤ h + a * s := by
  refine ⟨u, huv.1, ?_⟩
  have hbd : b ≤ b * d := by
    simpa using Nat.mul_le_mul_left b huv.2.2.1
  exact hbd.trans huv.2.2.2.2

theorem earliest_valley
    {a b h U D : ℕ} (hex : ∃ s : ℕ, 1 ≤ s ∧ b ≤ h + a * s)
    {u d : ℕ} (huv : valleyAllowed a b h U D u d) :
    valleyAllowed a b h U D (earliestRises a b h hex) 1 ∧
    earliestRises a b h hex + 1 ≤ u + d := by
  have hs := Nat.find_spec hex
  have hsu : earliestRises a b h hex ≤ u := by
    apply Nat.find_min'
    refine ⟨huv.1, ?_⟩
    have hbd : b ≤ b * d := by
      simpa using Nat.mul_le_mul_left b huv.2.2.1
    exact hbd.trans huv.2.2.2.2
  refine ⟨⟨hs.1, hsu.trans_lt huv.2.1, le_rfl, huv.2.2.1.trans_lt huv.2.2.2.1, ?_⟩, ?_⟩
  · simpa [earliestRises] using hs.2
  · have huvd := huv.2.2.1
    omega

theorem earlier_valley_iff
    {a b h U D u d : ℕ} (hex : ∃ s : ℕ, 1 ≤ s ∧ b ≤ h + a * s)
    (huv : valleyAllowed a b h U D u d) :
    (∃ s t, valleyAllowed a b h U D s t ∧
      (s + t < u + d ∨
        (s + t = u + d ∧ (s : ℤ) - t < (u : ℤ) - d))) ↔
      earliestRises a b h hex < u ∨ 1 < d := by
  have hmin {s t : ℕ} (hst : valleyAllowed a b h U D s t) :
      earliestRises a b h hex ≤ s := by
    apply Nat.find_min'
    refine ⟨hst.1, ?_⟩
    have hbt : b ≤ b * t := by
      simpa using Nat.mul_le_mul_left b hst.2.2.1
    exact hbt.trans hst.2.2.2.2
  constructor
  · rintro ⟨s, t, hst, hearly⟩
    have ht := hst.2.2.1
    have hms := hmin hst
    have hmu := hmin huv
    omega
  · intro hlt
    refine ⟨earliestRises a b h hex, 1, (earliest_valley hex huv).1, Or.inl ?_⟩
    have hmu := hmin huv
    have hd := huv.2.2.1
    omega

end RationalDyckStatistics

#print axioms RationalDyckStatistics.shortRise_pairs
#print axioms RationalDyckStatistics.shortFall_pairs
#print axioms RationalDyckStatistics.earlier_valley_iff
