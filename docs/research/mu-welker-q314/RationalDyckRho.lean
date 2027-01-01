import RationalDyckRestriction

namespace RationalDyckRho

open RationalDyckRestriction RationalDyckMaxExtension RationalDyckStatistics

/-- The least positive number of rises permitting one fall from weighted height h. -/
noncomputable def threshold (a b h : ℤ)
    (hex : ∃ s : ℕ, 0 < s ∧ b ≤ h + a * s) : ℕ := by
  classical
  exact Nat.find hex

theorem threshold_le_rises {a b h : ℤ} (hb : 0 ≤ b) (p : Peak)
    (hp : 0 ≤ endpoint a b h [p]) :
    ∃ s : ℕ, 0 < s ∧ b ≤ h + a * s := by
  have hfall : 1 ≤ (p.falls : ℤ) := by exact_mod_cast p.falls_pos
  have hmul := mul_le_mul_of_nonneg_left hfall hb
  simp [endpoint, height, rises, falls] at hp
  exact ⟨p.rises, p.rises_pos, by linarith⟩

/-- The local test is equivalent to the explicit least-rise-count formula. -/
theorem movable_iff_threshold {a b h : ℤ} (ha : 0 ≤ a)
    (hex : ∃ s : ℕ, 0 < s ∧ b ≤ h + a * s) (p : Peak) :
    movable a b h p ↔ 1 < p.falls ∨ threshold a b h hex < p.rises := by
  classical
  unfold threshold movable
  have hs := Nat.find_spec hex
  constructor
  · rintro (hh | ⟨hu, hb⟩)
    · exact Or.inl hh
    · right
      have hn : 0 < p.rises - 1 := by omega
      have hc : ((p.rises - 1 : ℕ) : ℤ) = (p.rises : ℤ) - 1 := by omega
      have hmin := Nat.find_min' hex (show 0 < p.rises - 1 ∧
        b ≤ h + a * ((p.rises - 1 : ℕ) : ℤ) from ⟨hn, hc.symm ▸ hb⟩)
      omega
  · rintro (hh | hu)
    · exact Or.inl hh
    · right
      have hcast : (Nat.find hex : ℤ) ≤ (p.rises : ℤ) - 1 := by omega
      have hm := mul_le_mul_of_nonneg_left hcast ha
      exact ⟨by omega, hs.2.trans (add_le_add_right hm h)⟩

/-- Count the nonterminal peaks satisfying the explicitly computable movable test. -/
noncomputable def rho (a b h : ℤ) : List Peak → ℕ
  | [] => 0
  | [_] => 0
  | p :: q :: w => by
    classical
    exact (if movable a b h p then 1 else 0) + rho a b (endpoint a b h [p]) (q :: w)

theorem rho_eq_marks_card (a b h : ℤ) (c : ℕ × ℕ) (w : List Peak) :
    rho a b h w = (marks a b h c w).card := by
  classical
  induction w generalizing c h with
  | nil => simp [rho, marks]
  | cons p w ih =>
      cases w with
      | nil => simp [rho, marks]
      | cons q w =>
          have hmem : pos c p ∉ marks a b (endpoint a b h [p]) (next c p) (q :: w) := by
            intro he
            exact pos_not_mem_tail c p (q :: w) (marks_subset _ _ _ _ _ _ he)
          rw [rho, marks, ih (endpoint a b h [p]) (next c p)]
          by_cases hm : movable a b h p
          · simp [hm, Finset.card_insert_of_notMem hmem, Nat.add_comm]
          · simp [hm]

end RationalDyckRho

#print axioms RationalDyckRho.movable_iff_threshold
#print axioms RationalDyckRho.rho_eq_marks_card
