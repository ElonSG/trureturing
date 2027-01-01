import RationalDyckWordBridge

namespace RationalDyckFTriangle

open RationalDyckMaxExtension RationalDyckWordBridge

abbrev Face := Finset (ℕ × ℤ)

def IsFace (a b n : ℕ) (F : Face) : Prop :=
  ∃ w : RawRationalWord a b n, ValleySet w = F

def IsFacet (a b n : ℕ) (F : Face) : Prop :=
  IsFace a b n F ∧ ∀ G : Face, IsFace a b n G → F ⊆ G → G ⊆ F

def FacetSizes (a b n : ℕ) (F : Face) : Set ℕ :=
  {i | ∃ G : Face, IsFacet a b n G ∧ F ⊆ G ∧ G.card = i}

def Row (a b n : ℕ) (F : Face) (i : ℕ) : Prop :=
  IsGreatest (FacetSizes a b n F) i

noncomputable def fTriangle (a b n i j : ℕ) : ℕ :=
  {F : Face | IsFace a b n F ∧ Row a b n F i ∧ F.card = j}.ncard

noncomputable def mu {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (w : RawRationalWord a b n) : ℕ :=
  capacity (source_words_have_peaks ha hb hn w).choose.val - 1

theorem row_of_extension {a b n i : ℕ} {w : RawRationalWord a b n}
    (h : RawExtensionRow w i) : Row a b n (ValleySet w) i := by
  obtain ⟨z, hsub, hmax, hcard⟩ := h.2
  constructor
  · refine ⟨ValleySet z, ⟨⟨z, rfl⟩, ?_⟩, hsub, hcard⟩
    rintro G ⟨u, rfl⟩ hz
    exact hmax u hz
  · intro j hj
    obtain ⟨G, hG, hF, hcount⟩ := hj
    obtain ⟨u, hu⟩ := hG.1
    subst G
    exact hcount ▸ h.1 u hF

theorem row_eq_mu {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (w : RawRationalWord a b n) : Row a b n (ValleySet w) (mu ha hb hn w) := by
  let p := (source_words_have_peaks ha hb hn w).choose
  have h : rawFromPeaks p = w := Subtype.ext (source_words_have_peaks ha hb hn w).choose_spec
  have hr : RawExtensionRow w (mu ha hb hn w) := by
    change RawExtensionRow w (capacity p.val - 1)
    exact h ▸ raw_maximum_extension_row ha hb hn p
  exact row_of_extension hr

theorem mu_eq_sum_minima {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (w : RationalPeakWord a b n) :
    mu ha hb hn (rawFromPeaks w) = (w.val.map fun p => min p.rises p.falls).sum - 1 := by
  have hc := row_eq_mu ha hb hn (rawFromPeaks w)
  have hw := row_of_extension (raw_maximum_extension_row ha hb hn w)
  exact le_antisymm (hw.2 hc.1) (hc.2 hw.1)

theorem valley_count_is_card {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (w : RawRationalWord a b n) :
    (rawValleys (0, 0) w.val).length = (ValleySet w).card := by
  obtain ⟨p, hp⟩ := source_words_have_peaks ha hb hn w
  have h : rawFromPeaks p = w := Subtype.ext hp
  rw [← h, ValleySet_card]
  exact congrArg List.length (rawValleys_steps (0, 0) p.val)

/-- The first formula from Q3.14, with both sides counted as finite sets. -/
theorem fTriangle_eq_card {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (i j : ℕ) :
    fTriangle a b n i j =
      {w : RawRationalWord a b n |
        mu ha hb hn w = i ∧ (rawValleys (0, 0) w.val).length = j}.ncard := by
  let words : Set (RawRationalWord a b n) :=
    {w | mu ha hb hn w = i ∧ (rawValleys (0, 0) w.val).length = j}
  have hi : ValleySet '' words = {F : Face | IsFace a b n F ∧ Row a b n F i ∧ F.card = j} := by
    ext F
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hw' : mu ha hb hn w = i ∧ (rawValleys (0, 0) w.val).length = j := hw
      exact ⟨⟨w, rfl⟩, hw'.1 ▸ row_eq_mu ha hb hn w, (valley_count_is_card ha hb hn w).symm.trans hw'.2⟩
    · rintro ⟨⟨w, rfl⟩, hi, hj⟩
      have hmu := row_eq_mu ha hb hn w
      have heq : mu ha hb hn w = i := le_antisymm (hi.2 hmu.1) (hmu.2 hi.1)
      exact ⟨w, ⟨heq, (valley_count_is_card ha hb hn w).trans hj⟩, rfl⟩
  unfold fTriangle
  rw [← hi]
  exact Set.ncard_image_of_injective words (raw_valley_injective ha hb hn)

end RationalDyckFTriangle

#print axioms RationalDyckFTriangle.fTriangle_eq_card
#print axioms RationalDyckFTriangle.mu_eq_sum_minima
