import RationalDyckIntervals

namespace Q313Successive

open RationalDyckMaxExtension RationalDyckWordBridge RationalDyckRestriction
  RationalDyckIntervals

/-- A preceding valley or the virtual origin is exactly one UD block earlier. -/
def Successive (breakpoints : List Position) (v : Position) : Prop :=
  ∃ u ∈ breakpoints, u.1 + 2 = v.1 ∧ u.2 = v.2

private theorem successive_head {c : ℕ × ℕ} {p : Peak} {ps : List Peak} (hps : ps ≠ []) :
    Successive (toSigned c :: valleyCoords c (p :: ps)) (pos c p) ↔
      p.rises = 1 ∧ p.falls = 1 := by
  rw [valleys_cons hps]
  constructor
  · rintro ⟨u, hu, htime, hheight⟩
    simp only [List.mem_cons] at hu
    rcases hu with rfl | rfl | hu
    · have h1 := p.rises_pos
      have h2 := p.falls_pos
      simp only [toSigned, pos, next] at htime hheight
      omega
    · omega
    · have hlt := valleys_strict _ hu
      change (pos c p).1 < u.1 at hlt
      omega
  · rintro ⟨hr, hf⟩
    refine ⟨toSigned c, by simp, ?_, ?_⟩
    · simp [toSigned, pos, next, hr, hf]
      omega
    · simp [toSigned, pos, next, hr, hf]

private theorem successive_tail {c : ℕ × ℕ} {p : Peak} {ps : List Peak}
    {v : Position} (hv : v ∈ valleyCoords (next c p) ps) :
    Successive (toSigned c :: valleyCoords c (p :: ps)) v ↔
      Successive (pos c p :: valleyCoords (next c p) ps) v := by
  have hps : ps ≠ [] := by rintro rfl; simp [valleyCoords, endpoints] at hv
  rw [valleys_cons hps]
  constructor
  · rintro ⟨u, hu, hu1, hu2⟩
    simp only [List.mem_cons] at hu
    rcases hu with rfl | hu
    · have hstrict := valleys_strict _ hv
      have hpr := p.rises_pos
      have hpf := p.falls_pos
      simp only [next, toSigned] at hu1 hstrict
      omega
    · exact ⟨u, List.mem_cons.mpr hu, hu1, hu2⟩
  · rintro ⟨u, hu, hu1, hu2⟩
    exact ⟨u, List.mem_cons_of_mem _ hu, hu1, hu2⟩

private theorem movable_iff_nonunit {h : ℤ} (hh : 0 ≤ h) (p : Peak) :
    movable 1 1 h p ↔ ¬ (p.rises = 1 ∧ p.falls = 1) := by
  have hu := p.rises_pos
  have hd := p.falls_pos
  unfold movable
  simp only [one_mul]
  omega

theorem mem_marks_iff_nonsuccessive {h : ℤ} {w : List Peak} (hw : Legal 1 1 h w)
    (c : ℕ × ℕ) (v : Position) :
    v ∈ marks 1 1 h c w ↔
      v ∈ valleyCoords c w ∧ ¬ Successive (toSigned c :: valleyCoords c w) v := by
  induction w generalizing h c with
  | nil => simp [marks, valleyCoords, endpoints]
  | cons p ps ih =>
      by_cases hps : ps = []
      · simp [hps, marks, valleyCoords, endpoints]
      have ht := ih (legal_tail hw) (next c p)
      constructor
      · intro hm
        rcases (marks_cons hps v).mp hm with ⟨rfl, hp⟩ | htail
        · refine ⟨by rw [valleys_cons hps]; simp, ?_⟩
          rw [successive_head hps]
          exact (movable_iff_nonunit (legal_start hw) p).mp hp
        · obtain ⟨hv, hn⟩ := ht.mp htail
          exact ⟨by rw [valleys_cons hps]; exact List.mem_cons_of_mem _ hv,
            fun hs => hn ((successive_tail hv).mp hs)⟩
      · rintro ⟨hv, hn⟩
        apply (marks_cons hps v).mpr
        rw [valleys_cons hps, List.mem_cons] at hv
        rcases hv with rfl | hv
        · exact Or.inl ⟨rfl, (movable_iff_nonunit (legal_start hw) p).mpr
            (fun hu => hn ((successive_head hps).mpr hu))⟩
        · exact Or.inr (ht.mpr ⟨hv, fun hs => hn ((successive_tail hv).mpr hs)⟩)

noncomputable def successiveValleys {n : ℕ} (w : RawRationalWord 1 1 n) : Finset Position := by
  classical
  exact (ValleySet w).filter (Successive ((0, 0) :: rawValleys (0, 0) w.val))

noncomputable def suc {n : ℕ} (w : RawRationalWord 1 1 n) : ℕ :=
  (successiveValleys w).card

theorem restriction_eq_nonsuccessive {n : ℕ} (hn : 0 < n)
    (w : RawRationalWord 1 1 n) (hw : RawMaximal w) :
    restrictionSet w = ValleySet w \ successiveValleys w := by
  classical
  obtain ⟨p, hp⟩ := source_words_have_peaks (by decide : 0 < (1 : ℕ)) (by decide) hn w
  have heq : rawFromPeaks p = w := Subtype.ext hp
  subst w
  rw [restrictionSet_eq_marks (by decide) (by decide) hn p (peak_facet_of_raw_maximal hw)]
  ext v
  change v ∈ marks 1 1 0 (0, 0) p.val ↔ _
  rw [mem_marks_iff_nonsuccessive (show Legal 1 1 0 p.val from p.property.2.2.2)]
  simp only [Finset.mem_sdiff, successiveValleys, Finset.mem_filter,
    rawFromPeaks, rawValleys_steps, ValleySet, List.mem_toFinset]
  have hz : toSigned (0, 0) = (0, 0) := by decide
  rw [hz]
  tauto

theorem restriction_card_add_suc {n : ℕ} (hn : 0 < n)
    (w : RawRationalWord 1 1 n) (hw : RawMaximal w) :
    (restrictionSet w).card + suc w = (ValleySet w).card := by
  have hsub : successiveValleys w ⊆ ValleySet w := by
    classical
    exact Finset.filter_subset _ _
  rw [restriction_eq_nonsuccessive hn w hw, Finset.card_sdiff_of_subset hsub, suc]
  have := Finset.card_le_card hsub
  omega

end Q313Successive

#print axioms Q313Successive.restriction_eq_nonsuccessive
#print axioms Q313Successive.restriction_card_add_suc
