import Q313Successive

namespace Q313Completion

open RationalDyckStatistics RationalDyckMaxExtension RationalDyckWordBridge
  RationalDyckRestriction RationalDyckIntervals Q313Successive

private def repeats (p : Peak) : ℕ := min p.rises p.falls - 1

private def lastPeak (p : Peak) : Peak :=
  ⟨p.rises - repeats p, p.falls - repeats p, by
    have := p.rises_pos
    have := p.falls_pos
    simp [repeats]
    omega, by
    have := p.rises_pos
    have := p.falls_pos
    simp [repeats]
    omega⟩

private def fill (p : Peak) : List Peak :=
  List.replicate (repeats p) unitPeak ++ [lastPeak p]

/-- In every block put the unit peaks first and the remaining peak last. -/
def complete (w : List Peak) : List Peak := w.flatMap fill

private theorem counts_fill (p : Peak) :
    rises (fill p) = p.rises ∧ falls (fill p) = p.falls := by
  have := p.rises_pos
  have := p.falls_pos
  simp [fill, lastPeak, repeats, unitPeak]

private theorem lastPeak_facet (p : Peak) :
    min (lastPeak p).rises (lastPeak p).falls = 1 := by
  have := p.rises_pos
  have := p.falls_pos
  simp [lastPeak, repeats]
  omega

theorem complete_refines (w : List Peak) : Refines w (complete w) := by
  induction w with
  | nil => exact Refines.nil
  | cons p ps ih => exact Refines.cons (counts_fill p).1 (counts_fill p).2 ih

theorem complete_facet (w : List Peak) : IsFacet (complete w) := by
  intro p hp
  obtain ⟨q, _, hq⟩ := List.mem_flatMap.mp hp
  rw [fill, List.mem_append] at hq
  rcases hq with hrep | hq
  · have hp' := (List.mem_replicate.mp hrep).2
    simp [hp', unitPeak]
  · have hp' := List.mem_singleton.mp hq
    exact hp' ▸ lastPeak_facet q

theorem complete_length (w : List Peak) : (complete w).length = capacity w := by
  induction w with
  | nil => rfl
  | cons p ps ih =>
      change (fill p ++ complete ps).length = min p.rises p.falls + capacity ps
      have := p.rises_pos
      have := p.falls_pos
      simp [fill, repeats, ih]
      omega

private theorem units_endpoint (h : ℤ) (k : ℕ) :
    endpoint 1 1 h (List.replicate k unitPeak) = h := by
  simp [endpoint, height, unitPeak]

private theorem units_legal {h : ℤ} (hh : 0 ≤ h) (k : ℕ) :
    Legal 1 1 h (List.replicate k unitPeak) := by
  intro j _
  rw [List.take_replicate, units_endpoint]
  exact hh

private theorem fill_legal {h : ℤ} {p : Peak} (hh : 0 ≤ h)
    (hp : 0 ≤ endpoint 1 1 h [p]) : Legal 1 1 h (fill p) := by
  apply legal_append (units_legal hh (repeats p))
  rw [units_endpoint]
  apply legal_singleton _ hh
  rw [← units_endpoint h (repeats p), ← endpoint_append]
  change 0 ≤ endpoint 1 1 h (fill p)
  simpa only [endpoint, (counts_fill p).1, (counts_fill p).2, rises_cons,
    falls_cons, rises_nil, falls_nil, Nat.add_zero] using hp

theorem complete_legal {h : ℤ} {w : List Peak} (hw : Legal 1 1 h w) :
    Legal 1 1 h (complete w) := by
  induction w generalizing h with
  | nil => exact hw
  | cons p ps ih =>
      change Legal 1 1 h (fill p ++ complete ps)
      apply legal_append (fill_legal (legal_start hw) (endpoint_pos hw))
      have he : endpoint 1 1 h (fill p) = endpoint 1 1 h [p] := by
        simp only [endpoint, (counts_fill p).1, (counts_fill p).2, rises_cons,
          falls_cons, rises_nil, falls_nil, Nat.add_zero]
      rw [he]
      exact ih (legal_tail hw)

private theorem complete_ne_nil {w : List Peak} (hw : w ≠ []) : complete w ≠ [] := by
  obtain ⟨p, ps, rfl⟩ := List.exists_cons_of_ne_nil hw
  change fill p ++ complete ps ≠ []
  simp [fill]

private theorem unit_unmarked (h : ℤ) : ¬ movable 1 1 h unitPeak := by
  simp [movable, unitPeak]

private theorem marks_units {h : ℤ} {w : List Peak} (hw : w ≠ [])
    (c : ℕ × ℕ) (k : ℕ) :
    marks 1 1 h c (List.replicate k unitPeak ++ w) =
      marks 1 1 h (c.1 + k, c.2 + k) w := by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
      have hne : List.replicate k unitPeak ++ w ≠ [] := by simp [hw]
      ext v
      rw [List.replicate_succ, List.cons_append, marks_cons hne]
      simp only [unit_unmarked h, and_false, false_or]
      have he : endpoint 1 1 h [unitPeak] = h := by
        simpa using units_endpoint h 1
      rw [he, ih]
      simp [next, unitPeak, Nat.add_assoc, Nat.add_comm 1 k]

private theorem after_fill (c : ℕ × ℕ) (p : Peak) :
    next (c.1 + repeats p, c.2 + repeats p) (lastPeak p) = next c p := by
  have := p.rises_pos
  have := p.falls_pos
  simp [next, lastPeak, repeats]

private theorem height_lastPeak (h : ℤ) (p : Peak) :
    endpoint 1 1 h [lastPeak p] = endpoint 1 1 h [p] := by
  have he : endpoint 1 1 h (fill p) = endpoint 1 1 h [p] := by
    simp only [endpoint, (counts_fill p).1, (counts_fill p).2, rises_cons,
      falls_cons, rises_nil, falls_nil, Nat.add_zero]
  rw [fill, endpoint_append, units_endpoint] at he
  exact he

/-- Every valley marked as nonsuccessive by the maximal refinement was already present. -/
theorem marks_complete_subset {h : ℤ} {w : List Peak} (hw : Legal 1 1 h w)
    (c : ℕ × ℕ) : marks 1 1 h c (complete w) ⊆ (valleyCoords c w).toFinset := by
  induction w generalizing h c with
  | nil => simp [complete, marks]
  | cons p ps ih =>
      change marks 1 1 h c (fill p ++ complete ps) ⊆ _
      rw [fill, List.append_assoc, List.singleton_append, marks_units (by simp)]
      by_cases hps : ps = []
      · simp [hps, complete, marks]
      intro v hv
      have hne := complete_ne_nil hps
      rcases (marks_cons hne v).mp hv with h | h
      · have hpos : pos (c.1 + repeats p, c.2 + repeats p) (lastPeak p) = pos c p := by
          simp only [pos, after_fill]
        rw [List.mem_toFinset, valleys_cons hps, List.mem_cons]
        exact Or.inl (h.1.trans hpos)
      · rw [height_lastPeak, after_fill] at h
        have hv' := ih (legal_tail hw) (next c p) h
        rw [List.mem_toFinset, valleys_cons hps, List.mem_cons]
        exact Or.inr (List.mem_toFinset.mp hv')

/-- The explicit completion yields the unique maximal path with this retained valley set. -/
theorem complete_is_earliest {n : ℕ} (hn : 0 < n) (w : RationalPeakWord 1 1 n) :
    ∃ q : RationalPeakWord 1 1 n, q.val = complete w.val ∧
      Earliest (ValleySet (rawFromPeaks w)) (rawFromPeaks q) := by
  have hr := complete_refines w.val
  let q : RationalPeakWord 1 1 n := ⟨complete w.val, complete_ne_nil w.property.1,
    hr.counts.1.trans w.property.2.1, hr.counts.2.trans w.property.2.2.1,
    complete_legal (show Legal 1 1 0 w.val from w.property.2.2.2)⟩
  have hf : IsFacet q.val := complete_facet w.val
  refine ⟨q, rfl, (earliest_iff_interval (by decide) (by decide) hn).mpr ⟨?_, ?_, ?_⟩⟩
  · exact raw_maximal_of_peak_maximal (by decide) (by decide) hn ((maximal_face_iff q).mpr hf)
  · rw [restrictionSet_eq_marks (by decide) (by decide) hn q hf]
    change marks 1 1 0 (0, 0) (complete w.val) ⊆ _
    exact fun _ hv => (mem_valley_set_iff w _).mpr (List.mem_toFinset.mp
      (marks_complete_subset (show Legal 1 1 0 w.val from w.property.2.2.2) (0, 0) hv))
  · exact (raw_subset_iff w q).mpr ((refines_iff_valley_subset (0, 0)
      w.property.1 q.property.1 hr.counts.1.symm hr.counts.2.symm).mp hr)

/-- Retaining a chosen set containing the nonsuccessive valleys has a unique inverse word. -/
theorem unique_collapse {n : ℕ} (hn : 0 < n)
    (F : RawRationalWord 1 1 n) (hF : RawMaximal F)
    (S : Finset Position) (hN : ValleySet F \ successiveValleys F ⊆ S) (hS : S ⊆ ValleySet F) :
    ∃! w : RawRationalWord 1 1 n, ValleySet w = S ∧
      ∃ p q : RationalPeakWord 1 1 n,
        rawFromPeaks p = w ∧ q.val = complete p.val ∧ rawFromPeaks q = F := by
  have hef : Earliest S F := (earliest_iff_interval (by decide) (by decide) hn).mpr
    ⟨hF, restriction_eq_nonsuccessive hn F hF ▸ hN, hS⟩
  obtain ⟨w, hw⟩ := subface (by decide) (by decide) hn F hS
  obtain ⟨p, hp⟩ := source_words_have_peaks (by decide) (by decide) hn w
  have hp' : rawFromPeaks p = w := Subtype.ext hp
  obtain ⟨q, hq, heq⟩ := complete_is_earliest hn p
  have hFE : Earliest (ValleySet (rawFromPeaks p)) F := (hp'.symm ▸ hw.symm ▸ hef)
  have hqF := earliest_unique (by decide) (by decide) hn heq hFE
  refine ⟨w, ⟨hw, p, q, hp', hq, hqF⟩, ?_⟩
  intro v hv
  exact raw_valley_injective (by decide) (by decide) hn (hv.1.trans hw.symm)

end Q313Completion

#print axioms Q313Completion.complete_is_earliest
#print axioms Q313Completion.unique_collapse
