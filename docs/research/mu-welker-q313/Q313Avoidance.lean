import RationalDyckRestriction

namespace Q313Avoidance

open DyckStep RationalDyckMaxExtension RationalDyckWordBridge RationalDyckRestriction

/-- Literal avoidance of the contiguous factor in Lemma 3.4. -/
def AvoidsUUDD {a b n : ℕ} (w : RawRationalWord a b n) : Prop :=
  ¬ [U, U, D, D] <:+: w.val

private theorem no_crossing {x y : List DyckStep}
    (hx : x.getLast? = some D) (hy : y.head? = some U) :
    [U, U, D, D] <:+: x ++ y ↔ [U, U, D, D] <:+: x ∨ [U, U, D, D] <:+: y := by
  rw [List.infix_append_iff_ne_nil]
  constructor
  · rintro (hh | hh | ⟨l, r, hl, hr, he, hleft, hright⟩)
    · exact Or.inl hh
    · exact Or.inr hh
    · obtain ⟨p, hp⟩ := List.suffix_iff_exists_eq_append.mp hleft
      obtain ⟨q, hq⟩ := List.prefix_iff_exists_eq_append.mp hright
      have hh₁ : l.getLast? = some D := by
        rw [hp, List.getLast?_append] at hx
        cases l with
        | nil => contradiction
        | cons _ _ => simpa using hx
      have hh₂ : r.head? = some U := by
        rw [hq, List.head?_append] at hy
        cases r with
        | nil => contradiction
        | cons _ _ => simpa using hy
      exfalso
      rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩ <;>
        simp_all; grind
  · exact fun h => h.elim Or.inl (fun hh => Or.inr (Or.inl hh))

private theorem factor_peak {p : Peak} :
    [U, U, D, D] <:+: peakSteps p ↔ 2 ≤ p.rises ∧ 2 ≤ p.falls := by
  constructor
  · intro h
    have hu := h.count_le U
    have hd := h.count_le D
    have hu' : ([U, U, D, D] : List DyckStep).count U = 2 := by decide
    have hd' : ([U, U, D, D] : List DyckStep).count D = 2 := by decide
    simp only [peakSteps, List.count_append, countU_replicateD, countD_replicateU,
      List.count_replicate_self, add_zero, zero_add, hu', hd'] at hu hd
    exact ⟨hu, hd⟩
  · rintro ⟨hu, hd⟩
    have hu' : p.rises = (p.rises - 2) + 2 := by omega
    have hd' : p.falls = 2 + (p.falls - 2) := by omega
    unfold peakSteps
    conv_rhs => skip
    conv in List.replicate p.rises U => rw [hu', List.replicate_add]
    conv in List.replicate p.falls D => rw [hd', List.replicate_add]
    simpa [List.append_assoc] using
      (List.infix_append' (List.replicate (p.rises - 2) U) [U, U, D, D]
        (List.replicate (p.falls - 2) D))

private theorem last_peak (p : Peak) : (peakSteps p).getLast? = some D := by
  have hp : p.falls ≠ 0 := Nat.ne_of_gt p.falls_pos
  simp [peakSteps, List.getLast?_replicate, hp]

private theorem first_nonempty (p : Peak) (ps : List Peak) :
    (steps (p :: ps)).head? = some U := by
  have hp : p.rises ≠ 0 := Nat.ne_of_gt p.rises_pos
  simp [steps, peakSteps, List.head?_replicate, hp]

theorem factor_iff_peak (ps : List Peak) :
    [U, U, D, D] <:+: steps ps ↔ ∃ p ∈ ps, 2 ≤ p.rises ∧ 2 ≤ p.falls := by
  induction ps with
  | nil =>
      simp [steps]
  | cons p ps ih =>
      cases ps with
      | nil =>
          simpa [steps] using (factor_peak (p := p))
      | cons q qs =>
          change ([U, U, D, D] <:+: peakSteps p ++ steps (q :: qs)) ↔ _
          rw [no_crossing (last_peak p) (first_nonempty q qs), factor_peak, ih]
          simp only [List.mem_cons]
          constructor
          · rintro (h | ⟨v, hv, hs⟩)
            · exact ⟨p, Or.inl rfl, h⟩
            · exact ⟨v, Or.inr hv, hs⟩
          · rintro ⟨v, rfl | h, hs⟩
            · exact Or.inl hs
            · exact Or.inr ⟨v, h, hs⟩

theorem avoids_iff_maximal {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (w : RawRationalWord a b n) :
    AvoidsUUDD w ↔ RawMaximal w := by
  obtain ⟨p, hp⟩ := source_words_have_peaks ha hb hn w
  have heq : rawFromPeaks p = w := Subtype.ext hp
  subst w
  change (¬ [U, U, D, D] <:+: steps p.val) ↔ _
  rw [factor_iff_peak]
  constructor
  · intro h
    apply raw_maximal_of_peak_maximal ha hb hn ((maximal_face_iff p).mpr ?_)
    intro v hv
    have hu := v.rises_pos
    have hd := v.falls_pos
    have h' : ¬ (2 ≤ v.rises ∧ 2 ≤ v.falls) := fun hv' => h ⟨v, hv, hv'⟩
    omega
  · rintro hw ⟨v, hv, hu, hd⟩
    have h := peak_facet_of_raw_maximal hw v hv
    omega

end Q313Avoidance

#print axioms Q313Avoidance.avoids_iff_maximal
