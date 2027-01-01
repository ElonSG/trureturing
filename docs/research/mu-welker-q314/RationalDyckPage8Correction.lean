import RationalDyckRestriction

namespace RationalDyckPage8Correction

open RationalDyckMaxExtension RationalDyckStatistics RationalDyckWordBridge
  RationalDyckRestriction DyckStep

def sharedPrefix : List DyckStep := [U, D, D]
def oldBlock : List DyckStep := [U, U, D, U, D, D]
def replacement : List DyckStep := [U, D, U, D, U, D]
def suffix : List DyckStep := [D, D, D]

def later : RawRationalWord 2 1 4 :=
  ⟨sharedPrefix ++ oldBlock ++ suffix, by decide, by decide, by
    intro k hk
    have h : k ≤ 12 := hk
    interval_cases k <;> decide⟩

def earlier : RawRationalWord 2 1 4 :=
  ⟨sharedPrefix ++ replacement ++ suffix, by decide, by decide, by
    intro k hk
    have h : k ≤ 12 := hk
    interval_cases k <;> decide⟩

private def laterPeaks : List Peak :=
  [⟨1, 2, by decide, by decide⟩, ⟨2, 1, by decide, by decide⟩,
    ⟨1, 5, by decide, by decide⟩]

private def earlierPeaks : List Peak :=
  [⟨1, 2, by decide, by decide⟩, ⟨1, 1, by decide, by decide⟩,
    ⟨1, 1, by decide, by decide⟩, ⟨1, 4, by decide, by decide⟩]

theorem example_facets : RawMaximal earlier ∧ RawMaximal later := by
  have hmax (ys : List Peak) (hys : ys ≠ []) (hf : IsFacet ys)
      (w : RawRationalWord 2 1 4) (hw : steps ys = w.val)
      (hu : rises ys = 4) (hd : falls ys = 8) : RawMaximal w := by
    have hl : Legal 2 1 0 ys := legal_of_steps (hw.symm ▸ w.property.2.2)
    let p : RationalPeakWord 2 1 4 := ⟨ys, hys, hu, hd, hl⟩
    have hraw : rawFromPeaks p = w := Subtype.ext hw
    rw [← hraw]
    exact raw_maximal_of_peak_maximal (by decide) (by decide) (by decide)
      ((maximal_face_iff p).mpr hf)
  constructor
  · apply hmax earlierPeaks (by decide) _ earlier rfl (by decide) (by decide)
    simp [earlierPeaks, IsFacet]
  · apply hmax laterPeaks (by decide) _ later rfl (by decide) (by decide)
    simp [laterPeaks, IsFacet]

theorem example_valleys :
    rawValleys (0, 0) earlier.val = [(3, -1), (5, -1), (7, -1)] ∧
    rawValleys (0, 0) later.val = [(3, -1), (6, 0)] := by decide

theorem example_order : Earlier earlier later := by
  unfold Earlier
  rw [example_valleys.1, example_valleys.2]
  exact List.Lex.cons (List.Lex.rel (Or.inl (by decide)))

/-- Both comparisons printed after inequality (3) fail at the example prefix. -/
theorem ratios_fail :
    ¬ ((sharedPrefix.count D + 1 : ℚ) / (sharedPrefix.count U + 1) ≤
      (sharedPrefix.count D + 3 : ℚ) / (sharedPrefix.count U + 3)) ∧
    ¬ ((sharedPrefix.count D + 2 : ℚ) / (sharedPrefix.count U + 2) ≤
      (sharedPrefix.count D + 3 : ℚ) / (sharedPrefix.count U + 3)) := by
  norm_num [sharedPrefix]

/-- For each new pair boundary, thrice its height equals the weighted sum of the old endpoints. -/
theorem pair_boundary_interpolation (a b h k : ℤ) :
    3 * (h + k * (a - b)) = (3 - k) * h + k * (h + 3 * (a - b)) := by ring

/-- The alternating replacement is legal from nonnegative start and end heights. -/
theorem replacement_legal {a b h : ℤ} (ha : 0 ≤ a) (h₀ : 0 ≤ h)
    (h₃ : 0 ≤ rawHeight a b h oldBlock) : RawLegal a b h replacement := by
  have hEnd : 0 ≤ h + 3 * (a - b) := by
    simp [rawHeight, height, oldBlock] at h₃
    linarith
  have h₁ : 0 ≤ h + (a - b) := by linarith
  have h₂ : 0 ≤ h + 2 * (a - b) := by linarith
  intro k hk
  have h : k ≤ 6 := hk
  interval_cases k <;>
    simp [rawHeight, height, replacement] <;> linarith

end RationalDyckPage8Correction

#print axioms RationalDyckPage8Correction.example_facets
#print axioms RationalDyckPage8Correction.example_order
#print axioms RationalDyckPage8Correction.ratios_fail
#print axioms RationalDyckPage8Correction.replacement_legal
