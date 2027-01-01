import RationalDyckMaxExtension

namespace RationalDyckWordBridge

open RationalDyckMaxExtension
open RationalDyckStatistics
open DyckStep

def peakSteps (p : Peak) : List DyckStep :=
  List.replicate p.rises U ++ List.replicate p.falls D

def steps : List Peak → List DyckStep
  | [] => []
  | p :: ps => peakSteps p ++ steps ps

def rawHeight (a b h : ℤ) (w : List DyckStep) : ℤ :=
  height a b h (w.count U) (w.count D)

def RawLegal (a b h : ℤ) (w : List DyckStep) : Prop :=
  ∀ k ≤ w.length, 0 ≤ rawHeight a b h (w.take k)

@[simp] theorem countU_replicateD (n : ℕ) : (List.replicate n D).count U = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ, List.count_cons] using ih

@[simp] theorem countD_replicateU (n : ℕ) : (List.replicate n U).count D = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ, List.count_cons] using ih

@[simp] theorem steps_append (x y : List Peak) : steps (x ++ y) = steps x ++ steps y := by
  induction x with
  | nil => rfl
  | cons p ps ih => simp [steps, ih, List.append_assoc]

@[simp] theorem steps_countU (w : List Peak) : (steps w).count U = rises w := by
  induction w with
  | nil => rfl
  | cons p ps ih => simp [steps, peakSteps, List.count_append, ih]

@[simp] theorem steps_countD (w : List Peak) : (steps w).count D = falls w := by
  induction w with
  | nil => rfl
  | cons p ps ih => simp [steps, peakSteps, List.count_append, ih]

@[simp] theorem rawHeight_steps (a b h : ℤ) (w : List Peak) :
    rawHeight a b h (steps w) = endpoint a b h w := by
  simp [rawHeight, endpoint]

theorem rawHeight_append (a b h : ℤ) (x y : List DyckStep) :
    rawHeight a b h (x ++ y) = rawHeight a b (rawHeight a b h x) y := by
  simp only [rawHeight, height, List.count_append, Nat.cast_add]
  ring

theorem rawLegal_append {a b h : ℤ} {x y : List DyckStep}
    (hx : RawLegal a b h x) (hy : RawLegal a b (rawHeight a b h x) y) :
    RawLegal a b h (x ++ y) := by
  intro k hk
  by_cases hp : k ≤ x.length
  · simpa [List.take_append_of_le_length hp] using hx k hp
  · have hd : k - x.length ≤ y.length := by simp only [List.length_append] at hk; omega
    rw [List.take_append, List.take_of_length_le (Nat.le_of_not_ge hp), rawHeight_append]
    exact hy _ hd

theorem peakSteps_legal {a b h : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 ≤ h)
    (p : Peak) (he : 0 ≤ height a b h p.rises p.falls) :
    RawLegal a b h (peakSteps p) := by
  intro k hk
  by_cases hright : k ≤ p.rises
  · unfold peakSteps
    rw [List.take_append_of_le_length (by simpa using hright), List.take_replicate]
    have hmin : min k p.rises = k := min_eq_left hright
    simpa [rawHeight, hmin, height] using
      (show 0 ≤ h + a * (k : ℤ) from add_nonneg hh (mul_nonneg ha (by positivity)))
  · have hkmax : k - p.rises ≤ p.falls := by simp [peakSteps] at hk; omega
    have hmin : min (k - p.rises) p.falls = k - p.rises := min_eq_left hkmax
    unfold peakSteps
    rw [List.take_append, List.take_of_length_le (by simp; omega)]
    simp [List.take_replicate, rawHeight, List.count_append, hmin]
    exact descent_preserves_height_above_endpoint hb (by exact_mod_cast hkmax) he

theorem steps_legal {a b h : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) {w : List Peak}
    (hw : Legal a b h w) : RawLegal a b h (steps w) := by
  induction w generalizing h with
  | nil =>
      have := hw 0 (by simp)
      simpa [steps, RawLegal, rawHeight, height] using this
  | cons p ps ih =>
      have hstart := hw 0 (by simp)
      have hfinish := hw 1 (by simp)
      have hp := peakSteps_legal ha hb (by simpa using hstart) p
        (by simpa [endpoint] using hfinish)
      have htail := ih (legal_tail hw)
      have he : rawHeight a b h (peakSteps p) = endpoint a b h [p] := by
        simpa [steps] using rawHeight_steps a b h [p]
      exact rawLegal_append hp (he.symm ▸ htail)

theorem legal_of_steps {a b h : ℤ} {w : List Peak}
    (hw : RawLegal a b h (steps w)) : Legal a b h w := by
  intro k _
  have hdecomp : steps w = steps (w.take k) ++ steps (w.drop k) := by
    rw [← steps_append, List.take_append_drop]
  have hlen : (steps (w.take k)).length ≤ (steps w).length := by
    rw [hdecomp, List.length_append]
    omega
  have hb := hw _ hlen
  rwa [hdecomp, List.take_append_of_le_length (le_refl _), List.take_length, rawHeight_steps] at hb

theorem steps_legal_iff {a b h : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (w : List Peak) :
    RawLegal a b h (steps w) ↔ Legal a b h w :=
  ⟨legal_of_steps, steps_legal ha hb⟩

def rawValleys (c : ℕ × ℕ) : List DyckStep → List (ℕ × ℤ)
  | D :: U :: ws =>
      toSigned (c.1, c.2 + 1) :: rawValleys (c.1, c.2 + 1) (U :: ws)
  | D :: ws => rawValleys (c.1, c.2 + 1) ws
  | U :: ws => rawValleys (c.1 + 1, c.2) ws
  | [] => []

theorem rawValleys_rises (c : ℕ × ℕ) (n : ℕ) (w : List DyckStep) :
    rawValleys c (List.replicate n U ++ w) = rawValleys (c.1 + n, c.2) w := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
      rw [List.replicate_succ, List.cons_append, rawValleys, ih]
      simp [show c.1 + 1 + n = c.1 + (n + 1) by omega]

theorem rawValleys_falls_nil (c : ℕ × ℕ) (n : ℕ) :
    rawValleys c (List.replicate n D) = [] := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
      cases n with
      | zero => rfl
      | succ n => simpa [List.replicate_succ, rawValleys] using ih (c.1, c.2 + 1)

theorem rawValleys_falls_next (c : ℕ × ℕ) (n : ℕ) (w : List DyckStep) :
    rawValleys c (List.replicate (n + 1) D ++ U :: w) =
      toSigned (c.1, c.2 + (n + 1)) :: rawValleys (c.1, c.2 + (n + 1)) (U :: w) := by
  induction n generalizing c with
  | zero =>
      cases w <;> simp [rawValleys]
  | succ n ih =>
      change rawValleys (c.1, c.2 + 1) (List.replicate (n + 1) D ++ U :: w) = _
      rw [ih]
      simp [show c.2 + 1 + (n+1) = c.2 + (n+1+1) by omega]

theorem steps_startsU (p : Peak) (w : List Peak) :
    ∃ xs, steps (p :: w) = U :: xs := by
  have hp := p.rises_pos
  obtain ⟨n, hn⟩ : ∃ n, p.rises = n + 1 := ⟨p.rises - 1, by omega⟩
  exact ⟨List.replicate n U ++ List.replicate p.falls D ++ steps w,
    by simp [steps, peakSteps, hn, List.replicate_succ]⟩

theorem rawValleys_steps (c : ℕ × ℕ) (w : List Peak) :
    rawValleys c (steps w) = valleyCoords c w := by
  induction w generalizing c with
  | nil => rfl
  | cons p ps ih =>
      rw [steps, peakSteps, List.append_assoc, rawValleys_rises]
      cases ps with
      | nil => simp [steps, rawValleys_falls_nil, valleyCoords, endpoints]
      | cons q qs =>
          obtain ⟨xs, hxs⟩ := steps_startsU q qs
          have hp := p.falls_pos
          obtain ⟨n, hn⟩ : ∃ n, p.falls = n + 1 := ⟨p.falls - 1, by omega⟩
          rw [hn, hxs, rawValleys_falls_next, ← hxs, ← hn, ih]
          rfl

theorem steps_decomposition (w : List DyckStep) :
    ∃ (left right : ℕ) (peaks : List Peak),
      w = List.replicate left D ++ steps peaks ++ List.replicate right U := by
  induction w with
  | nil => exact ⟨0, 0, [], rfl⟩
  | cons s w ih =>
      obtain ⟨left, right, peaks, hw⟩ := ih
      cases s with
      | D => exact ⟨left + 1, right, peaks, by simp [hw, List.replicate_succ]⟩
      | U =>
          cases left with
          | zero =>
              cases peaks with
              | nil => exact ⟨0, right + 1, [], by simp [hw, steps, List.replicate_succ]⟩
              | cons p ps =>
                  let q : Peak := ⟨p.rises + 1, p.falls, by omega, p.falls_pos⟩
                  exact ⟨0, right, q :: ps, by simp [hw, q, steps, peakSteps, List.replicate_succ]⟩
          | succ left =>
              let p : Peak := ⟨1, left + 1, by decide, by omega⟩
              exact ⟨0, right, p :: peaks, by simp [hw, p, steps, peakSteps, List.append_assoc]⟩

theorem steps_of_U_to_D {w : List DyckStep} {xs ys : List DyckStep}
    (hf : w = U :: xs) (hl : w = ys ++ [D]) : ∃ peaks, steps peaks = w := by
  obtain ⟨left, right, peaks, hw⟩ := steps_decomposition w
  have hleft : left = 0 := by
    cases left with
    | zero => rfl
    | succ left =>
        have he := hf.symm.trans hw
        simp [List.replicate_succ] at he
  have hright : right = 0 := by
    cases right with
    | zero => rfl
    | succ right =>
        have he : ys ++ [D] = (List.replicate left D ++ steps peaks ++ List.replicate right U) ++ [U] := by
          rw [← hl, hw]
          simp [List.replicate_succ', List.append_assoc]
        have he := congrArg List.getLast? he
        simp at he
  exact ⟨peaks, by simpa [hleft, hright] using hw.symm⟩

abbrev RawRationalWord (a b n : ℕ) :=
  {w : List DyckStep // w.count U = n * b ∧ w.count D = n * a ∧ RawLegal a b 0 w}

theorem raw_startsU {a b n : ℕ} (hb : 0 < b) (hn : 0 < n) (w : RawRationalWord a b n) :
    ∃ t, w.val = U :: t := by
  obtain ⟨w, hu, hd, hlegal⟩ := w
  cases w with
  | nil =>
      have := Nat.mul_pos hn hb
      simp at hu
      omega
  | cons s t =>
      cases s with
      | U => exact ⟨t, rfl⟩
      | D =>
          have hprefix := hlegal 1 (by simp)
          have hb' : (0 : ℤ) < b := by exact_mod_cast hb
          simp [rawHeight, height] at hprefix
          omega

theorem raw_endsD {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (w : RawRationalWord a b n) : ∃ t, w.val = t ++ [D] := by
  obtain ⟨t, ht⟩ := raw_startsU hb hn w
  have hnw : w.val ≠ [] := by simp [ht]
  refine ⟨w.val.dropLast, ?_⟩
  have hsplit := List.dropLast_append_getLast hnw
  cases he : w.val.getLast hnw with
  | D => simpa [he] using hsplit.symm
  | U =>
      have htotal : rawHeight a b 0 w.val = 0 := by
        simp only [rawHeight, height, w.property.1, w.property.2.1, Nat.cast_mul]
        ring
      have hpre := w.property.2.2 (w.val.dropLast.length) (by simp)
      have hs : w.val = w.val.dropLast ++ [U] := by simpa [he] using hsplit.symm
      have htake : w.val.take w.val.dropLast.length = w.val.dropLast := by
        rw [show w.val.take w.val.dropLast.length = (w.val.dropLast ++ [U]).take w.val.dropLast.length from
          congrArg (List.take w.val.dropLast.length) hs,
          List.take_append_of_le_length (le_refl _), List.take_length]
      rw [htake] at hpre
      rw [hs, rawHeight_append] at htotal
      have ha' : (0 : ℤ) < a := by exact_mod_cast ha
      simp [rawHeight, height] at htotal
      unfold rawHeight height at hpre
      omega

theorem source_words_have_peaks {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (w : RawRationalWord a b n) :
    ∃ p : RationalPeakWord a b n, steps p.val = w.val := by
  obtain ⟨xs, hf⟩ := raw_startsU hb hn w
  obtain ⟨ys, hl⟩ := raw_endsD ha hb hn w
  obtain ⟨p, hp⟩ := steps_of_U_to_D hf hl
  have hne : p ≠ [] := by
    intro he
    simp [he, steps, hf] at hp
  have hlegal : Legal a b 0 p := legal_of_steps (hp.symm ▸ w.property.2.2)
  exact ⟨⟨p, hne, by simpa [← hp] using w.property.1,
    by simpa [← hp] using w.property.2.1, hlegal⟩, hp⟩

def rawFromPeaks {a b n : ℕ} (w : RationalPeakWord a b n) : RawRationalWord a b n :=
  ⟨steps w.val, by simpa using w.property.2.1, by simpa using w.property.2.2.1,
    steps_legal (by positivity) (by positivity) w.property.2.2.2⟩

def ValleySet {a b n : ℕ} (w : RawRationalWord a b n) : Finset (ℕ × ℤ) :=
  (rawValleys (0, 0) w.val).toFinset

def RawMaximal {a b n : ℕ} (w : RawRationalWord a b n) : Prop :=
  ∀ z : RawRationalWord a b n, ValleySet w ⊆ ValleySet z → ValleySet z ⊆ ValleySet w

def RawExtensionRow {a b n : ℕ} (w : RawRationalWord a b n) (i : ℕ) : Prop :=
  (∀ z : RawRationalWord a b n, ValleySet w ⊆ ValleySet z → (ValleySet z).card ≤ i) ∧
  ∃ z : RawRationalWord a b n, ValleySet w ⊆ ValleySet z ∧ RawMaximal z ∧ (ValleySet z).card = i

theorem valleyCoords_nodup (c : ℕ × ℕ) (w : List Peak) : (valleyCoords c w).Nodup := by
  have hp := (endpoints_pairwise c w).imp (fun {x y} h => show x ≠ y from
    fun hxy => (ne_of_lt h) (congrArg Prod.fst hxy))
  have hp' : (endpoints c w).Nodup := hp
  have hl : (endpoints c w).dropLast.Nodup := hp'.sublist (List.dropLast_sublist _)
  exact hl.map toSigned_injective

theorem ValleySet_card {a b n : ℕ} (w : RationalPeakWord a b n) :
    (ValleySet (rawFromPeaks w)).card = (valleyCoords (0, 0) w.val).length := by
  unfold ValleySet rawFromPeaks
  simp only [rawValleys_steps]
  exact List.toFinset_card_of_nodup (valleyCoords_nodup (0, 0) w.val)

theorem raw_subset_iff {a b n : ℕ} (w z : RationalPeakWord a b n) :
    ValleySet (rawFromPeaks w) ⊆ ValleySet (rawFromPeaks z) ↔ ContainsFace w.val z.val := by
  simp [ValleySet, rawFromPeaks, ContainsFace, Finset.subset_iff, rawValleys_steps]

theorem raw_maximal_of_peak_maximal {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    {w : RationalPeakWord a b n} (hw : MaximalFace w) : RawMaximal (rawFromPeaks w) := by
  intro z hz
  obtain ⟨p, hp⟩ := source_words_have_peaks ha hb hn z
  have he : rawFromPeaks p = z := Subtype.ext hp
  rw [← he] at hz ⊢
  exact (raw_subset_iff p w).mpr (hw p ((raw_subset_iff w p).mp hz))

theorem raw_maximum_extension_row {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (w : RationalPeakWord a b n) :
    RawExtensionRow (rawFromPeaks w) (capacity w.val - 1) := by
  obtain ⟨hub, z, hface, hf, hcount⟩ := all_faces_extension_row w
  constructor
  · intro u hu
    obtain ⟨p, hp⟩ := source_words_have_peaks ha hb hn u
    have he : rawFromPeaks p = u := Subtype.ext hp
    rw [← he] at hu ⊢
    rw [ValleySet_card]
    exact hub p ((raw_subset_iff w p).mp hu)
  · exact ⟨rawFromPeaks z, (raw_subset_iff w z).mpr hface,
      raw_maximal_of_peak_maximal ha hb hn ((maximal_face_iff z).mpr hf), ValleySet_card z ▸ hcount⟩

theorem source_maximum_extension_row {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (w : RawRationalWord a b n) :
    ∃ p : RationalPeakWord a b n, steps p.val = w.val ∧
      RawExtensionRow w (capacity p.val - 1) := by
  obtain ⟨p, hp⟩ := source_words_have_peaks ha hb hn w
  have he : rawFromPeaks p = w := Subtype.ext hp
  exact ⟨p, hp, he ▸ raw_maximum_extension_row ha hb hn p⟩

theorem raw_word_length (w : List DyckStep) : w.length = w.count U + w.count D := by
  induction w with
  | nil => rfl
  | cons a t ih =>
      cases a <;> simp [ih, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

instance rawRationalWord_finite (a b n : ℕ) : Finite (RawRationalWord a b n) := by
  let : Fintype DyckStep := Fintype.ofEquiv Bool
    {toFun := fun b => if b then U else D,
     invFun := fun s => s == U,
     left_inv := by intro b; cases b <;> decide,
     right_inv := by intro s; cases s <;> decide}
  let f (w : RawRationalWord a b n) : List.Vector DyckStep (n * b + n * a) :=
    ⟨w.val, by rw [raw_word_length, w.property.1, w.property.2.1]⟩
  exact Finite.of_injective f
    (fun _ _ he => Subtype.ext (congrArg (fun v : List.Vector DyckStep (n * b + n * a) => v.val) he))

theorem RawExtensionRow.unique {a b n : ℕ} {w : RawRationalWord a b n} {i j : ℕ}
    (hi : RawExtensionRow w i) (hj : RawExtensionRow w j) : i = j := by
  obtain ⟨p, hp, _, hpi⟩ := hi.2
  obtain ⟨q, hq, _, hqj⟩ := hj.2
  have hij := hj.1 p hp
  have hji := hi.1 q hq
  exact Nat.le_antisymm (hpi ▸ hij) (hqj ▸ hji)

theorem endpoints_injective (c : ℕ × ℕ) : Function.Injective (endpoints c) := by
  intro v w he
  induction v generalizing c w with
  | nil => cases w <;> simp [endpoints] at he ⊢
  | cons p v ih =>
      cases w with
      | nil => simp [endpoints] at he
      | cons q w =>
          have hh : (c.1 + p.rises, c.2 + p.falls) = (c.1 + q.rises, c.2 + q.falls) ∧
              endpoints (c.1 + p.rises, c.2 + p.falls) v =
                endpoints (c.1 + q.rises, c.2 + q.falls) w := List.cons.inj he
          have hp : p = q := by
            apply Peak.ext
            · have hfst := congrArg Prod.fst hh.1
              simpa using hfst
            · have hsnd := congrArg Prod.snd hh.1
              simpa using hsnd
          subst q
          exact congrArg (List.cons p) (ih _ hh.2)

theorem raw_valley_injective {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n) :
    Function.Injective (ValleySet (a := a) (b := b) (n := n)) := by
  intro v w h
  obtain ⟨v', hv'⟩ := source_words_have_peaks ha hb hn v
  obtain ⟨w', hw'⟩ := source_words_have_peaks ha hb hn w
  have hv : rawFromPeaks v' = v := Subtype.ext hv'
  have hw : rawFromPeaks w' = w := Subtype.ext hw'
  rw [← hv, ← hw] at h ⊢
  have huv : rises v'.val = rises w'.val := v'.property.2.1.trans w'.property.2.1.symm
  have hdv : falls v'.val = falls w'.val := v'.property.2.2.1.trans w'.property.2.2.1.symm
  have h1 := (refines_iff_valley_subset (0, 0) v'.property.1 w'.property.1 huv hdv).mpr
    ((raw_subset_iff v' w').mp h.le)
  have h2 := (refines_iff_valley_subset (0, 0) w'.property.1 v'.property.1 huv.symm hdv.symm).mpr
    ((raw_subset_iff w' v').mp h.ge)
  let r (x y : ℕ × ℕ) := x.1 < y.1
  have : Std.Antisymm r := ⟨fun _ _ hxy hyx => (Nat.lt_asymm hxy hyx).elim⟩
  have : Std.Irrefl r := ⟨fun x => Nat.lt_irrefl x.1⟩
  have hmem (e : ℕ × ℕ) : e ∈ endpoints (0, 0) v'.val ↔ e ∈ endpoints (0, 0) w'.val :=
    ⟨h1.endpoint_subset _ e, h2.endpoint_subset _ e⟩
  have he := (endpoints_pairwise (0, 0) v'.val).eq_of_mem_iff
    (endpoints_pairwise (0, 0) w'.val) hmem
  exact Subtype.ext (congrArg steps (endpoints_injective (0, 0) he))

end RationalDyckWordBridge

#print axioms RationalDyckWordBridge.steps_legal_iff
#print axioms RationalDyckWordBridge.rawValleys_steps
#print axioms RationalDyckWordBridge.source_words_have_peaks
#print axioms RationalDyckWordBridge.source_maximum_extension_row
#print axioms RationalDyckWordBridge.raw_valley_injective
