import RationalDyckStatistics

namespace RationalDyckMaxExtension

open RationalDyckStatistics (height shortRise_pairs shortFall_pairs)

/-- One nonempty ascent followed by one nonempty descent. -/
structure Peak where
  rises : ℕ
  falls : ℕ
  rises_pos : 0 < rises
  falls_pos : 0 < falls
  deriving DecidableEq

@[ext] theorem Peak.ext {p q : Peak} (hu : p.rises = q.rises) (hd : p.falls = q.falls) :
    p = q := by
  obtain ⟨u, d, _, _⟩ := p
  obtain ⟨u', d', _, _⟩ := q
  simp at hu hd
  subst u'
  subst d'
  rfl

def rises (w : List Peak) : ℕ := (w.map Peak.rises).sum

def falls (w : List Peak) : ℕ := (w.map Peak.falls).sum

def endpoint (a b h : ℤ) (w : List Peak) : ℤ :=
  height a b h (rises w) (falls w)

/-- Nonnegative heights at the block boundaries, including the starting point. -/
def Legal (a b h : ℤ) (w : List Peak) : Prop :=
  ∀ k ≤ w.length, 0 ≤ endpoint a b h (w.take k)

def IsFacet (w : List Peak) : Prop :=
  ∀ p ∈ w, min p.rises p.falls = 1

/-- Maximum possible number of peaks in a refinement retaining every boundary. -/
def capacity (w : List Peak) : ℕ :=
  (w.map fun p => min p.rises p.falls).sum

@[simp] theorem rises_append (x y : List Peak) : rises (x ++ y) = rises x + rises y := by
  simp [rises]

@[simp] theorem falls_append (x y : List Peak) : falls (x ++ y) = falls x + falls y := by
  simp [falls]

@[simp] theorem endpoint_nil (a b h : ℤ) : endpoint a b h [] = h := by
  simp [endpoint, height, rises, falls]

theorem endpoint_append (a b h : ℤ) (x y : List Peak) :
    endpoint a b h (x ++ y) = endpoint a b (endpoint a b h x) y := by
  simp only [endpoint, rises_append, falls_append, Nat.cast_add, height]
  ring

theorem legal_append {a b h : ℤ} {x y : List Peak}
    (hx : Legal a b h x) (hy : Legal a b (endpoint a b h x) y) :
    Legal a b h (x ++ y) := by
  intro k hk
  by_cases hp : k ≤ x.length
  · simpa [List.take_append_of_le_length hp] using hx k hp
  · have hdiff : k - x.length ≤ y.length := by simp only [List.length_append] at hk; omega
    rw [List.take_append, List.take_of_length_le (Nat.le_of_not_ge hp), endpoint_append]
    exact hy _ hdiff

theorem length_le_rises (w : List Peak) : w.length ≤ rises w := by
  induction w with
  | nil => simp [rises]
  | cons p w ih =>
      simp only [List.length_cons, rises, List.map_cons, List.sum_cons] at *
      have := p.rises_pos
      omega

theorem length_le_falls (w : List Peak) : w.length ≤ falls w := by
  induction w with
  | nil => simp [falls]
  | cons p w ih =>
      simp only [List.length_cons, falls, List.map_cons, List.sum_cons] at *
      have := p.falls_pos
      omega

def unitPeak : Peak := ⟨1, 1, by decide, by decide⟩

def longFall (p : Peak) : Peak := ⟨1, p.falls - p.rises + 1, by decide, by omega⟩

def longRise (p : Peak) : Peak := ⟨p.rises - p.falls + 1, 1, by omega, by decide⟩

def splitPeak (p : Peak) : List Peak :=
  if p.rises ≤ p.falls then
    List.replicate (p.rises - 1) unitPeak ++ [longFall p]
  else
    longRise p :: List.replicate (p.falls - 1) unitPeak

@[simp] theorem rises_replicate (k : ℕ) (p : Peak) :
    rises (List.replicate k p) = k * p.rises := by
  simp [rises]

@[simp] theorem falls_replicate (k : ℕ) (p : Peak) :
    falls (List.replicate k p) = k * p.falls := by
  simp [falls]

@[simp] theorem rises_cons (p : Peak) (w : List Peak) : rises (p :: w) = p.rises + rises w := rfl

@[simp] theorem falls_cons (p : Peak) (w : List Peak) : falls (p :: w) = p.falls + falls w := rfl

@[simp] theorem rises_nil : rises [] = 0 := rfl

@[simp] theorem falls_nil : falls [] = 0 := rfl

theorem splitPeak_counts (p : Peak) :
    rises (splitPeak p) = p.rises ∧ falls (splitPeak p) = p.falls := by
  have hu := p.rises_pos
  have hd := p.falls_pos
  unfold splitPeak
  split <;> simp [unitPeak, longRise, longFall] <;> omega

theorem splitPeak_length (p : Peak) : (splitPeak p).length = min p.rises p.falls := by
  have hu := p.rises_pos
  have hd := p.falls_pos
  unfold splitPeak
  split <;> simp <;> omega

theorem splitPeak_facet (p : Peak) : IsFacet (splitPeak p) := by
  intro q hq
  unfold splitPeak at hq
  split at hq
  · rcases List.mem_append.mp hq with h | h
    · obtain ⟨_, rfl⟩ := List.mem_replicate.mp h
      decide
    · have h' := List.mem_singleton.mp h
      subst q
      simp [longFall]
  · rcases List.mem_cons.mp hq with rfl | h
    · simp [longRise]
    · obtain ⟨_, rfl⟩ := List.mem_replicate.mp h
      decide

theorem splitPeak_legal {a b h : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 ≤ h)
    (p : Peak) (hend : 0 ≤ height a b h p.rises p.falls) :
    Legal a b h (splitPeak p) := by
  intro k hk
  have hu := p.rises_pos
  have hd := p.falls_pos
  by_cases hfull : k = (splitPeak p).length
  · rw [hfull, List.take_length]
    simpa [endpoint, (splitPeak_counts p).1, (splitPeak_counts p).2] using hend
  · by_cases hzero : k = 0
    · simpa [hzero] using hh
    · have hlt : k < (splitPeak p).length := lt_of_le_of_ne hk hfull
      rw [splitPeak_length] at hlt
      unfold splitPeak
      split
      · rename_i hud
        rw [List.take_append_of_le_length (by simp; omega), List.take_replicate]
        have hmin : min k (p.rises - 1) = k := min_eq_left (by omega)
        simpa [hmin, endpoint, unitPeak] using
          (shortRise_pairs hb hh (show (p.rises : ℤ) ≤ p.falls by exact_mod_cast hud)
            (show 0 ≤ (k : ℤ) by positivity)
            (show (k : ℤ) ≤ p.rises by exact_mod_cast (show k ≤ p.rises by omega)) hend)
      · rename_i hdu
        obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have hmin : ((k : ℕ) : ℤ) ≤ ((p.falls - 1 : ℕ) : ℤ) := by
          exact_mod_cast (show k ≤ p.falls - 1 by omega)
        simp [List.take_replicate, endpoint, unitPeak, longRise, min_eq_left hmin]
        have hcast : ((p.rises - p.falls : ℕ) : ℤ) = p.rises - p.falls := by
          exact Int.ofNat_sub (by omega)
        rw [hcast]
        have kh : (0 : ℤ) ≤ k := by positivity
        have hbound := shortFall_pairs ha hh (show (p.falls : ℤ) ≤ p.rises by exact_mod_cast (by omega))
          (show (1 : ℤ) ≤ k + 1 by omega)
          (show (k : ℤ) + 1 ≤ p.falls by exact_mod_cast (show k + 1 ≤ p.falls by omega)) hend
        simpa [add_assoc, add_left_comm, add_comm] using hbound

/-- Refining each old peak independently preserves its endpoint step counts. -/
inductive Refines : List Peak → List Peak → Prop
  | nil : Refines [] []
  | cons {p : Peak} {tail first rest : List Peak}
      (hu : rises first = p.rises) (hd : falls first = p.falls)
      (hr : Refines tail rest) : Refines (p :: tail) (first ++ rest)

theorem Refines.length_le_capacity {w z : List Peak} (h : Refines w z) :
    z.length ≤ capacity w := by
  induction h with
  | nil => simp [capacity]
  | @cons p tail first rest hu hd _ ih =>
      have hfirst : first.length ≤ min p.rises p.falls := le_min
        (hu ▸ length_le_rises first) (hd ▸ length_le_falls first)
      simp [capacity] at ih ⊢
      omega

theorem Refines.counts {w z : List Peak} (h : Refines w z) :
    rises z = rises w ∧ falls z = falls w := by
  induction h with
  | nil => simp
  | cons hu hd _ ih => simp [hu, hd, ih]

theorem Refines.eq_of_isFacet {w z : List Peak} (hr : Refines w z) (hf : IsFacet w) :
    z = w := by
  induction hr with
  | nil => rfl
  | @cons p tail first rest hu hd _ ih =>
      have hmin := hf p (by simp)
      have hfirst : first.length ≤ 1 := hmin ▸ le_min
        (hu ▸ length_le_rises first) (hd ▸ length_le_falls first)
      have hpos : 0 < first.length := by
        apply List.length_pos_iff.mpr
        intro he
        have := p.rises_pos
        simp [he] at hu
        omega
      have hs : first.length = 1 := by omega
      obtain ⟨q, rfl⟩ := List.length_eq_one_iff.mp hs
      have heq : q = p := Peak.ext (by simpa using hu) (by simpa using hd)
      have ht : rest = tail := ih (fun q hq => hf q (List.mem_cons_of_mem p hq))
      simp [heq, ht]

def extend : List Peak → List Peak
  | [] => []
  | p :: q => splitPeak p ++ extend q

theorem extend_refines (w : List Peak) : Refines w (extend w) := by
  induction w with
  | nil => exact Refines.nil
  | cons p q ih => exact Refines.cons (splitPeak_counts p).1 (splitPeak_counts p).2 ih

theorem extend_facet (w : List Peak) : IsFacet (extend w) := by
  induction w with
  | nil => simp [IsFacet, extend]
  | cons p q ih =>
      intro x hx
      rcases List.mem_append.mp hx with hp | hq
      · exact splitPeak_facet p x hp
      · exact ih x hq

theorem extend_length (w : List Peak) : (extend w).length = capacity w := by
  induction w with
  | nil => rfl
  | cons p q ih => simp [extend, capacity, splitPeak_length p, ih]

theorem legal_tail {a b h : ℤ} {p : Peak} {q : List Peak}
    (hw : Legal a b h (p :: q)) :
    Legal a b (endpoint a b h [p]) q := by
  intro k hk
  have heq : (p :: q).take (k + 1) = [p] ++ q.take k := rfl
  rw [← endpoint_append, ← heq]
  exact hw (k + 1) (by simp; omega)

theorem extend_legal {a b h : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {w : List Peak} (hw : Legal a b h w) : Legal a b h (extend w) := by
  induction w generalizing h with
  | nil => exact hw
  | cons p q ih =>
      have hstart := hw 0 (by simp)
      have hfinish := hw 1 (by simp)
      have hsplit := splitPeak_legal ha hb (by simpa using hstart) p
        (by simpa [endpoint] using hfinish)
      have hq := ih (legal_tail hw)
      have hsame : endpoint a b h (splitPeak p) = endpoint a b h [p] := by
        simp [endpoint, (splitPeak_counts p).1, (splitPeak_counts p).2]
      exact legal_append hsplit (hsame ▸ hq)

/-- Maximum extension size in the peak representation, measured in valleys. -/
theorem maximum_valley_count {a b h : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {w : List Peak} (hw : Legal a b h w) :
    (∀ z, Refines w z → z.length - 1 ≤ capacity w - 1) ∧
    ∃ z, Refines w z ∧ Legal a b h z ∧ IsFacet z ∧ z.length - 1 = capacity w - 1 := by
  refine ⟨fun _ hz => Nat.sub_le_sub_right hz.length_le_capacity 1, extend w, ?_⟩
  exact ⟨extend_refines w, extend_legal ha hb hw, extend_facet w, by rw [extend_length]⟩

/-- The cumulative step counts at all noninitial block endpoints,
including the endpoint of the entire word. -/
def endpoints (c : ℕ × ℕ) : List Peak → List (ℕ × ℕ)
  | [] => []
  | p :: ps =>
    let e := (c.1 + p.rises, c.2 + p.falls)
    e :: endpoints e ps

def endCounts (c : ℕ × ℕ) (w : List Peak) : ℕ × ℕ :=
  (c.1 + rises w, c.2 + falls w)

theorem endCounts_append (c : ℕ × ℕ) (x y : List Peak) :
    endCounts c (x ++ y) = endCounts (endCounts c x) y := by
  simp [endCounts, Nat.add_assoc]

theorem endpoints_append (c : ℕ × ℕ) (x y : List Peak) :
    endpoints c (x ++ y) = endpoints c x ++ endpoints (endCounts c x) y := by
  induction x generalizing c with
  | nil => simp [endpoints, endCounts]
  | cons p ps ih =>
      simp [endpoints, ih, endCounts, Nat.add_assoc]

theorem endpoints_length (c : ℕ × ℕ) (w : List Peak) :
    (endpoints c w).length = w.length := by
  induction w generalizing c with
  | nil => rfl
  | cons p ps ih => simp [endpoints, ih]

theorem endCounts_mem_endpoints (c : ℕ × ℕ) {w : List Peak} (hw : w ≠ []) :
    endCounts c w ∈ endpoints c w := by
  induction w generalizing c with
  | nil => contradiction
  | cons p ps ih =>
      cases ps with
      | nil => simp [endCounts, endpoints]
      | cons q qs =>
          apply List.mem_cons_of_mem
          simpa [endCounts, Nat.add_assoc] using
            (ih (c.1 + p.rises, c.2 + p.falls) (by simp))

theorem endpoints_mem_prefix (c : ℕ × ℕ) {w : List Peak} {e : ℕ × ℕ} :
    e ∈ endpoints c w ↔ ∃ x y : List Peak, w = x ++ y ∧ x ≠ [] ∧ endCounts c x = e := by
  induction w generalizing c with
  | nil => simp [endpoints]
  | cons p ps ih =>
      constructor
      · intro he
        rcases List.mem_cons.mp he with he | he
        · exact ⟨[p], ps, rfl, by simp, by simpa [endCounts] using he.symm⟩
        · obtain ⟨x, y, hps, _, hcount⟩ := (ih _).mp he
          exact ⟨p :: x, y, by simp [hps], by simp, by simpa [endCounts, Nat.add_assoc] using hcount⟩
      · rintro ⟨x, y, hxy, hx, he⟩
        rw [hxy, endpoints_append, ← he]
        exact List.mem_append_left _ (endCounts_mem_endpoints c hx)

theorem endpoints_strict_first (c : ℕ × ℕ) {w : List Peak} {e : ℕ × ℕ}
    (he : e ∈ endpoints c w) : c.1 < e.1 := by
  obtain ⟨x, _, _, hx, hc⟩ := (endpoints_mem_prefix c).mp he
  rw [← hc]
  have hlen : 0 < x.length := List.length_pos_iff.mpr hx
  have := length_le_rises x
  simp [endCounts]
  omega

theorem endpoints_pairwise (c : ℕ × ℕ) (w : List Peak) :
    (endpoints c w).Pairwise fun x y => x.1 < y.1 := by
  induction w generalizing c with
  | nil => simp [endpoints]
  | cons p ps ih =>
      exact List.pairwise_cons.mpr
        ⟨fun _ he => endpoints_strict_first _ he, ih _⟩

theorem Refines.endpoint_subset (c : ℕ × ℕ) {w z : List Peak} (hr : Refines w z) :
    ∀ e ∈ endpoints c w, e ∈ endpoints c z := by
  induction hr generalizing c with
  | nil => simp [endpoints]
  | @cons p tail first rest hu hd _ ih =>
      intro e he
      rw [endpoints_append]
      have hfirst : first ≠ [] := by
        intro hf
        simp [hf] at hu
        have := p.rises_pos
        omega
      have hc : endCounts c first = (c.1 + p.rises, c.2 + p.falls) := by simp [endCounts, hu, hd]
      rcases List.mem_cons.mp he with he | he
      · apply List.mem_append_left
        rw [he, ← hc]
        exact endCounts_mem_endpoints c hfirst
      · apply List.mem_append_right
        rw [hc]
        exact ih _ _ he

theorem refines_of_endpoint_subset (c : ℕ × ℕ) {w z : List Peak}
    (hu : rises z = rises w) (hd : falls z = falls w)
    (hs : ∀ e ∈ endpoints c w, e ∈ endpoints c z) : Refines w z := by
  induction w generalizing c z with
  | nil =>
      have hz : z = [] := by
        apply List.length_eq_zero_iff.mp
        have := length_le_rises z
        simp at hu
        omega
      subst z
      exact Refines.nil
  | cons p tail ih =>
      let t : ℕ × ℕ := (c.1 + p.rises, c.2 + p.falls)
      have ht : t ∈ endpoints c z := hs t (by simp [endpoints, t])
      obtain ⟨first, rest, hz, _, htfirst⟩ := (endpoints_mem_prefix c).mp ht
      have hufirst : rises first = p.rises := by
        have hp := congrArg Prod.fst htfirst
        simp [endCounts, t] at hp
        omega
      have hdfirst : falls first = p.falls := by
        have hp := congrArg Prod.snd htfirst
        simp [endCounts, t] at hp
        omega
      have hurest : rises rest = rises tail := by
        simp [hz, hufirst] at hu
        exact hu
      have hdrest : falls rest = falls tail := by
        simp [hz, hdfirst] at hd
        exact hd
      have hrest : ∀ e ∈ endpoints t tail, e ∈ endpoints t rest := by
        intro e he
        have heg : e ∈ endpoints c z := hs e (List.mem_cons_of_mem _ he)
        rw [hz, endpoints_append, htfirst, List.mem_append] at heg
        rcases heg with hl | hr
        · obtain ⟨x, y, hfirst, _, hx⟩ := (endpoints_mem_prefix c).mp hl
          have hle : rises x ≤ rises first := by rw [hfirst, rises_append]; omega
          have hgt : t.1 < e.1 := endpoints_strict_first t he
          have hxe := congrArg Prod.fst hx
          simp [endCounts] at hxe
          simp [t] at hgt
          omega
        · exact hr
      rw [hz]
      exact Refines.cons hufirst hdfirst (ih t hurest hdrest hrest)

theorem refines_iff_endpoint_subset (c : ℕ × ℕ) {w z : List Peak} :
    Refines w z ↔ rises w = rises z ∧ falls w = falls z ∧
      (∀ e ∈ endpoints c w, e ∈ endpoints c z) := by
  constructor
  · intro h
    exact ⟨h.counts.1.symm, h.counts.2.symm, h.endpoint_subset c⟩
  · rintro ⟨hu, hd, hs⟩
    exact refines_of_endpoint_subset c hu.symm hd.symm hs

/-- The source's literal signed coordinate, from the cumulative word counts. -/
def toSigned (e : ℕ × ℕ) : ℕ × ℤ := (e.1 + e.2, (e.1 : ℤ) - e.2)

theorem toSigned_injective : Function.Injective toSigned := by
  intro e f h
  have hu := congrArg Prod.fst h
  have hd := congrArg Prod.snd h
  simp [toSigned] at hu hd
  apply Prod.ext <;> omega

def valleyCoords (c : ℕ × ℕ) (w : List Peak) : List (ℕ × ℤ) :=
  (endpoints c w).dropLast.map toSigned

def boundaryCoords (c : ℕ × ℕ) (w : List Peak) : List (ℕ × ℤ) :=
  (endpoints c w).map toSigned

theorem endpoints_eq_append (c : ℕ × ℕ) {w : List Peak} (hw : w ≠ []) :
    endpoints c w = (endpoints c w).dropLast ++ [endCounts c w] := by
  induction w generalizing c with
  | nil => contradiction
  | cons p ps ih =>
      cases ps with
      | nil => simp [endpoints, endCounts]
      | cons q qs =>
          simpa [endpoints, endCounts, Nat.add_assoc] using
            congrArg (List.cons (c.1 + p.rises, c.2 + p.falls))
              (ih (c.1 + p.rises, c.2 + p.falls) (by simp))

theorem boundaryCoords_eq_append (c : ℕ × ℕ) {w : List Peak} (hw : w ≠ []) :
    boundaryCoords c w = valleyCoords c w ++ [toSigned (endCounts c w)] := by
  change (endpoints c w).map toSigned =
    (endpoints c w).dropLast.map toSigned ++ [toSigned (endCounts c w)]
  rw [← List.map_singleton, ← List.map_append, ← endpoints_eq_append c hw]

theorem refines_iff_valley_subset (c : ℕ × ℕ) {w z : List Peak}
    (hw : w ≠ []) (hz : z ≠ [])
    (hu : rises w = rises z) (hd : falls w = falls z) :
    Refines w z ↔ ∀ e ∈ valleyCoords c w, e ∈ valleyCoords c z := by
  have he : endCounts c w = endCounts c z := by simp [endCounts, hu, hd]
  rw [refines_iff_endpoint_subset c]
  simp only [hu, hd, true_and]
  constructor
  · intro h e hmem
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
    have hp' : p ∈ endpoints c w := by
      rw [endpoints_eq_append c hw]
      exact List.mem_append_left _ hp
    have hq := h p hp'
    have hbound : toSigned p ∈ boundaryCoords c z :=
      List.mem_map.mpr ⟨p, hq, rfl⟩
    rw [boundaryCoords_eq_append c hz, List.mem_append] at hbound
    rcases hbound with hv | hf
    · exact hv
    · have hpEnd : p = endCounts c w := by
        apply toSigned_injective
        simpa [he] using List.mem_singleton.mp hf
      have hlt : p.1 < (endCounts c w).1 := by
        have hpair := endpoints_pairwise c w
        rw [endpoints_eq_append c hw, List.pairwise_append] at hpair
        exact hpair.2.2 _ hp _ (List.mem_singleton_self _)
      exact (ne_of_lt hlt) (congrArg Prod.fst hpEnd) |>.elim
  · intro h e he'
    have hs : toSigned e ∈ boundaryCoords c w := List.mem_map.mpr ⟨e, he', rfl⟩
    rw [boundaryCoords_eq_append c hw, List.mem_append] at hs
    have hin : toSigned e ∈ boundaryCoords c z := by
      rw [boundaryCoords_eq_append c hz, List.mem_append]
      rcases hs with hv | hf
      · exact Or.inl (h _ hv)
      · exact Or.inr (he ▸ hf)
    obtain ⟨q, hq, hsame⟩ := List.mem_map.mp hin
    rwa [toSigned_injective hsame] at hq

@[simp] theorem valleyCoords_length (c : ℕ × ℕ) (w : List Peak) :
    (valleyCoords c w).length = w.length - 1 := by
  simp [valleyCoords, endpoints_length]

def ContainsFace (w z : List Peak) : Prop :=
  ∀ e ∈ valleyCoords (0, 0) w, e ∈ valleyCoords (0, 0) z

abbrev RationalPeakWord (a b n : ℕ) :=
  {w : List Peak // w ≠ [] ∧ rises w = n * b ∧ falls w = n * a ∧ Legal a b 0 w}

theorem all_faces_extension_row {a b n : ℕ} (w : RationalPeakWord a b n) :
    (∀ z : RationalPeakWord a b n, ContainsFace w.val z.val →
      (valleyCoords (0, 0) z.val).length ≤ capacity w.val - 1) ∧
    ∃ z : RationalPeakWord a b n, ContainsFace w.val z.val ∧ IsFacet z.val ∧
      (valleyCoords (0, 0) z.val).length = capacity w.val - 1 := by
  obtain ⟨ub, z, hr, hz, hf, hc⟩ := maximum_valley_count
    (show (0 : ℤ) ≤ a by positivity) (show (0 : ℤ) ≤ b by positivity) w.property.2.2.2
  constructor
  · intro z' h
    rw [valleyCoords_length]
    have hu : rises w.val = rises z'.val := w.property.2.1.trans z'.property.2.1.symm
    have hd : falls w.val = falls z'.val := w.property.2.2.1.trans z'.property.2.2.1.symm
    exact ub _ ((refines_iff_valley_subset (0, 0) w.property.1 z'.property.1 hu hd).mpr h)
  · have hne : z ≠ [] := by
      intro he
      have huw : rises w.val = 0 := by simpa [he] using hr.counts.1.symm
      have := length_le_rises w.val
      have := List.length_pos_iff.mpr w.property.1
      omega
    refine ⟨⟨z, hne, hr.counts.1.trans w.property.2.1, hr.counts.2.trans w.property.2.2.1, hz⟩, ?_,
      hf, by simpa using hc⟩
    exact (refines_iff_valley_subset (0, 0) w.property.1 hne
      hr.counts.1.symm hr.counts.2.symm).mp hr

def MaximalFace {a b n : ℕ} (w : RationalPeakWord a b n) : Prop :=
  ∀ z : RationalPeakWord a b n, ContainsFace w.val z.val → ContainsFace z.val w.val

theorem maximal_face_iff {a b n : ℕ} (w : RationalPeakWord a b n) :
    MaximalFace w ↔ IsFacet w.val := by
  have href (z : RationalPeakWord a b n) :
      Refines w.val z.val ↔ ContainsFace w.val z.val :=
    refines_iff_valley_subset (0, 0) w.property.1 z.property.1
      (w.property.2.1.trans z.property.2.1.symm) (w.property.2.2.1.trans z.property.2.2.1.symm)
  constructor
  · intro hm
    obtain ⟨_, z, hwz, hf, _⟩ := all_faces_extension_row w
    have hzw := hm z hwz
    have hz : Refines z.val w.val :=
      (refines_iff_valley_subset (0, 0) z.property.1 w.property.1
        (z.property.2.1.trans w.property.2.1.symm) (z.property.2.2.1.trans w.property.2.2.1.symm)).mpr hzw
    have he := hz.eq_of_isFacet hf
    rw [he]
    exact hf
  · intro hf z hwz
    have he := ((href z).mpr hwz).eq_of_isFacet hf
    rw [he]
    exact fun _ h => h

end RationalDyckMaxExtension

#print axioms RationalDyckMaxExtension.maximum_valley_count
#print axioms RationalDyckMaxExtension.all_faces_extension_row
#print axioms RationalDyckMaxExtension.maximal_face_iff
