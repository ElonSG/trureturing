import RationalDyckRestriction

namespace RationalDyckIntervals

open RationalDyckMaxExtension RationalDyckWordBridge RationalDyckRestriction

private def merge (p q : Peak) : Peak :=
  ⟨p.rises + q.rises, p.falls + q.falls, by have := p.rises_pos; omega,
    by have := p.falls_pos; omega⟩

/-- Retaining a chosen subset of valleys amounts to merging adjacent peaks. -/
theorem select_valleys {a b h : ℤ} (S : Finset Position)
    (p : Peak) (w : List Peak) (c : ℕ × ℕ) (hw : Legal a b h (p :: w)) :
    ∃ z : List Peak, z ≠ [] ∧ Legal a b h z ∧ rises z = rises (p :: w) ∧
      falls z = falls (p :: w) ∧
      ∀ e : Position, e ∈ valleyCoords c z ↔ e ∈ S ∧ e ∈ valleyCoords c (p :: w) := by
  induction w generalizing p c h with
  | nil =>
      refine ⟨[p], by simp, hw, rfl, rfl, ?_⟩
      simp [valleyCoords, endpoints]
  | cons q w ih =>
      have hne : q :: w ≠ [] := by simp
      by_cases hp : pos c p ∈ S
      · obtain ⟨z, hzne, hzl, hzu, hzd, hz⟩ :=
          ih q (next c p) (legal_tail hw)
        refine ⟨p :: z, by simp, legal_append (x := [p])
          (legal_singleton p (legal_start hw) (endpoint_pos hw)) hzl,
          by simp [hzu], by simp [hzd], ?_⟩
        intro e
        rw [valleys_cons hzne, valleys_cons hne, List.mem_cons, List.mem_cons, hz]
        constructor
        · rintro (rfl | ⟨he, hv⟩)
          · exact ⟨hp, Or.inl rfl⟩
          · exact ⟨he, Or.inr hv⟩
        · rintro ⟨he, h | hv⟩
          · exact Or.inl h
          · exact Or.inr ⟨he, hv⟩
      · let m := merge p q
        have hqe : endpoint a b h [m] = endpoint a b h [p, q] :=
          endpoints_same (by simp [m, merge]) (by simp [m, merge])
        have hw' : Legal a b h ([p,q] ++ w) := hw
        have hme : 0 ≤ endpoint a b h [m] := by
          rw [hqe]
          exact legal_end (legal_prefix hw')
        have hrest : Legal a b (endpoint a b h [m]) w := by
          rw [hqe]
          exact legal_suffix hw'
        have hm : Legal a b h (m :: w) := legal_append (x := [m])
          (legal_singleton m (legal_start hw) hme) hrest
        have hu : rises (m :: w) = rises (p :: q :: w) := by simp [m, merge, Nat.add_assoc]
        have hd : falls (m :: w) = falls (p :: q :: w) := by simp [m, merge, Nat.add_assoc]
        obtain ⟨z, hzne, hzl, hzu, hzd, hz⟩ := ih m c hm
        refine ⟨z, hzne, hzl, hzu.trans hu, hzd.trans hd, ?_⟩
        have hv : valleyCoords c (m :: w) = valleyCoords (next c p) (q :: w) := by
          by_cases hnil : w = []
          · simp [hnil, valleyCoords, endpoints]
          have hc : next c m = next (next c p) q := by simp [next, m, merge, Nat.add_assoc]
          rw [valleys_cons hnil, valleys_cons hnil]
          simp [pos, hc]
        intro e
        rw [hz, hv, valleys_cons hne, List.mem_cons]
        constructor
        · exact fun ⟨he, h⟩ => ⟨he, Or.inr h⟩
        · rintro ⟨he, rfl | h⟩
          · exact (hp he).elim
          · exact ⟨he, h⟩

theorem subface {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (w : RawRationalWord a b n) {S : Finset Position} (hS : S ⊆ ValleySet w) :
    RationalDyckFTriangle.IsFace a b n S := by
  obtain ⟨p, hp⟩ := source_words_have_peaks ha hb hn w
  have heq : rawFromPeaks p = w := Subtype.ext hp
  obtain ⟨q, qs, hq⟩ := List.exists_cons_of_ne_nil p.property.1
  have hlegal := p.property.2.2.2
  rw [hq] at hlegal
  obtain ⟨z, hzne, hzl, hzu, hzd, hz⟩ := select_valleys S q qs (0, 0) hlegal
  let u : RationalPeakWord a b n := ⟨z, hzne, hzu.trans (hq ▸ p.property.2.1),
    hzd.trans (hq ▸ p.property.2.2.1), hzl⟩
  refine ⟨rawFromPeaks u, ?_⟩
  ext e
  rw [mem_valley_set_iff]
  change e ∈ valleyCoords (0, 0) z ↔ _
  rw [hz, ← hq, ← mem_valley_set_iff p, heq]
  exact ⟨And.left, fun he => ⟨he, hS he⟩⟩

noncomputable def restrictionSet {a b n : ℕ} (w : RawRationalWord a b n) : Finset Position := by
  classical
  exact (ValleySet w).filter (Restricted w)

@[simp] theorem mem_restrictionSet {a b n : ℕ} (w : RawRationalWord a b n) (e : Position) :
    e ∈ restrictionSet w ↔ Restricted w e := by
  classical
  simp only [restrictionSet, Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨h.1, h⟩⟩

theorem restrictionSet_eq_marks {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (w : RationalPeakWord a b n) (hf : RationalDyckMaxExtension.IsFacet w.val) :
    restrictionSet (rawFromPeaks w) = marks a b 0 (0, 0) w.val := by
  ext e
  rw [mem_restrictionSet, restriction_iff_marks ha hb hn w hf]

theorem restriction_subset {a b n : ℕ} (w : RawRationalWord a b n) :
    restrictionSet w ⊆ ValleySet w :=
  fun e he => ((mem_restrictionSet w e).mp he).1

def Earliest {a b n : ℕ} (S : Finset Position) (w : RawRationalWord a b n) : Prop :=
  RawMaximal w ∧ S ⊆ ValleySet w ∧
    ∀ v : RawRationalWord a b n, RawMaximal v → S ⊆ ValleySet v → ¬ Earlier v w

private theorem earlier_wf {a b n : ℕ} :
    WellFounded (@Earlier a b n) := by
  let _ : IsStrictOrder (RawRationalWord a b n) Earlier :=
    { irrefl := fun v => earlier_irrefl v
      trans := fun _ _ _ => earlier_trans }
  exact Set.wellFoundedOn_univ.mp (Set.toFinite Set.univ).wellFoundedOn

theorem earliest_iff_interval {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    {S : Finset Position} {w : RawRationalWord a b n} :
    Earliest S w ↔ RawMaximal w ∧ restrictionSet w ⊆ S ∧ S ⊆ ValleySet w := by
  constructor
  · rintro ⟨hw, hS, he⟩
    refine ⟨hw, ?_, hS⟩
    intro e hem
    obtain ⟨_, v, hv, hlt, hv'⟩ := (mem_restrictionSet w e).mp hem
    by_contra hnot
    exact he v hv (fun t ht => hv' t (hS ht) (fun h => hnot (h ▸ ht))) hlt
  · rintro ⟨hw, hR, hS⟩
    refine ⟨hw, hS, ?_⟩
    intro v hv hvS hlt
    obtain ⟨e, he, hmiss⟩ := raw_first_difference ha hb hn hv hw hlt
    exact hmiss (hvS (hR ((mem_restrictionSet w e).mpr he)))

theorem earliest_unique {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    {S : Finset Position} {v w : RawRationalWord a b n} (hv : Earliest S v) (hw : Earliest S w) :
    v = w := by
  rcases earlier_trichotomy ha hb hn v w with h | h | h
  · exact (hw.2.2 v hv.1 hv.2.1 h).elim
  · exact h
  · exact (hv.2.2 w hw.1 hw.2.1 h).elim

theorem earliest_exists_row {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    {S : Finset Position} (hS : RationalDyckFTriangle.IsFace a b n S) :
    ∃ w : RawRationalWord a b n, Earliest S w ∧
      RationalDyckFTriangle.Row a b n S (ValleySet w).card := by
  obtain ⟨p, rfl⟩ := hS
  obtain ⟨_, _, hub, q, hq, hqm, hqc⟩ := source_maximum_extension_row ha hb hn p
  let T : Set (RawRationalWord a b n) :=
    {w | RawMaximal w ∧ ValleySet p ⊆ ValleySet w ∧ (ValleySet w).card = (ValleySet q).card}
  obtain ⟨w, hw, hmin⟩ := earlier_wf.has_min T ⟨q, hqm, hq, rfl⟩
  have hw' : RawMaximal w ∧ ValleySet p ⊆ ValleySet w ∧ (ValleySet w).card = (ValleySet q).card := hw
  rcases hw' with ⟨hwm, hwp, hwc⟩
  refine ⟨w, ⟨hwm, hwp, ?_⟩, RationalDyckFTriangle.row_of_extension ⟨?_, w, hwp, hwm, rfl⟩⟩
  · intro v hv hvp hlt
    obtain ⟨e, z, hzm, hzw, hew, hev, hinter⟩ := source_shelling ha hb hn hv hwm hlt
    have hsub : (ValleySet w).erase e ⊆ ValleySet z := by
      rw [← hinter]
      exact Finset.inter_subset_left
    have hzp : ValleySet p ⊆ ValleySet z := by
      intro y hy
      exact hsub (Finset.mem_erase.mpr ⟨fun h => hev (h ▸ hvp hy), hwp hy⟩)
    have hstrict : (ValleySet w).erase e ⊂ ValleySet z := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
      intro h
      have hzw' : ValleySet z ⊆ ValleySet w := h ▸ Finset.erase_subset _ _
      have hez := hzm w hzw' hew
      exact Finset.notMem_erase e _ (h.symm ▸ hez)
    have hc := Finset.card_lt_card hstrict
    rw [Finset.card_erase_of_mem hew] at hc
    have hzmax := hub z hzp
    exact hmin z ⟨hzm, hzp, by omega⟩ hzw
  · intro u hu
    have hc := hub u hu
    omega

theorem row_of_earliest {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    {S : Finset Position} {w : RawRationalWord a b n} (hS : Earliest S w) :
    RationalDyckFTriangle.Row a b n S (ValleySet w).card := by
  obtain ⟨v, hv, hrow⟩ := earliest_exists_row ha hb hn (subface ha hb hn w hS.2.1)
  rwa [earliest_unique ha hb hn hv hS] at hrow

end RationalDyckIntervals

#print axioms RationalDyckIntervals.subface
#print axioms RationalDyckIntervals.earliest_iff_interval
#print axioms RationalDyckIntervals.row_of_earliest
