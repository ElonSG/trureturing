import RationalDyckFTriangle

namespace RationalDyckRestriction

open RationalDyckMaxExtension RationalDyckWordBridge RationalDyckStatistics

abbrev Position := ℕ × ℤ

def before (x y : Position) : Prop :=
  x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2

instance : Std.Irrefl before := ⟨fun x h => by unfold before at h; omega⟩
instance : Std.Asymm before := ⟨fun _ _ h k => by unfold before at h k; omega⟩
instance : Std.Trichotomous before := ⟨fun x y h k => by
  unfold before at h k
  apply Prod.ext <;> omega⟩
instance : IsTrans Position before := ⟨fun _ _ _ h k => by unfold before at *; omega⟩

def next (c : ℕ × ℕ) (p : Peak) : ℕ × ℕ :=
  (c.1 + p.rises, c.2 + p.falls)

def pos (c : ℕ × ℕ) (p : Peak) : Position := toSigned (next c p)

theorem pos_eq {c : ℕ × ℕ} {p q : Peak} (h : pos c p = pos c q) : p = q := by
  have he := toSigned_injective h
  exact Peak.ext (Nat.add_left_cancel (congrArg Prod.fst he))
    (Nat.add_left_cancel (congrArg Prod.snd he))

theorem before_iff (c : ℕ × ℕ) (p q : Peak) :
    before (pos c p) (pos c q) ↔
    p.rises + p.falls < q.rises + q.falls ∨
    p.rises + p.falls = q.rises + q.falls ∧
      (p.rises : ℤ) - p.falls < (q.rises : ℤ) - q.falls := by
  unfold before pos next toSigned
  simp only [Nat.cast_add]
  omega

theorem lex_heads {x y : Position} {xs ys : List Position}
    (h : List.Lex before (x :: xs) (y :: ys)) :
    before x y ∨ x = y ∧ List.Lex before xs ys := by
  cases h with
  | rel h => exact Or.inl h
  | cons h => exact Or.inr ⟨rfl, h⟩

def movable (a b h : ℤ) (p : Peak) : Prop :=
  1 < p.falls ∨ (1 < p.rises ∧ b ≤ h + a * ((p.rises : ℤ) - 1))

noncomputable def marks (a b h : ℤ) (c : ℕ × ℕ) : List Peak → Finset Position
  | [] => ∅
  | [_] => ∅
  | p :: q :: w => by
      classical
      exact if movable a b h p then
        insert (pos c p) (marks a b (endpoint a b h [p]) (next c p) (q :: w))
      else marks a b (endpoint a b h [p]) (next c p) (q :: w)

theorem marks_cons {a b h : ℤ} {c : ℕ × ℕ} {p : Peak} {w : List Peak} (hw : w ≠ [])
    (v : Position) :
    v ∈ marks a b h c (p :: w) ↔
      (v = pos c p ∧ movable a b h p) ∨
      v ∈ marks a b (endpoint a b h [p]) (next c p) w := by
  classical
  cases w with
  | nil => contradiction
  | cons q w =>
      rw [marks]
      split <;> simp_all

theorem valleys_cons {c : ℕ × ℕ} {p : Peak} {w : List Peak} (hw : w ≠ []) :
    valleyCoords c (p :: w) = pos c p :: valleyCoords (next c p) w := by
  cases w with
  | nil => contradiction
  | cons q w => rfl

theorem valleys_strict (c : ℕ × ℕ) {w : List Peak} {e : Position}
    (he : e ∈ valleyCoords c w) : c.1 + c.2 < e.1 := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
  obtain ⟨x, y, _, hx, hcount⟩ := (endpoints_mem_prefix c).mp ((List.dropLast_sublist _).subset ht)
  have hp := List.length_pos_iff.mpr hx
  have hu := length_le_rises x
  rw [← hcount]
  simp only [toSigned, endCounts]
  omega

theorem pos_not_mem_tail (c : ℕ × ℕ) (p : Peak) (w : List Peak) :
    pos c p ∉ valleyCoords (next c p) w := by
  intro hv
  have h := valleys_strict _ hv
  exact (Nat.lt_irrefl _) h

theorem marks_subset (a b h : ℤ) (c : ℕ × ℕ) (w : List Peak) :
    ∀ v ∈ marks a b h c w, v ∈ valleyCoords c w := by
  induction w generalizing c h with
  | nil => simp [marks]
  | cons p ps ih =>
      by_cases hn : ps = []
      · simp [hn, marks]
      intro v hv
      rw [valleys_cons hn, List.mem_cons]
      rcases (marks_cons hn v).mp hv with hv | hv
      · exact Or.inl hv.1
      · exact Or.inr (ih _ _ _ hv)

theorem facet_tail {p : Peak} {w : List Peak} (hf : IsFacet (p :: w)) : IsFacet w :=
  fun q hq => hf q (List.mem_cons_of_mem p hq)

theorem endpoint_pos {a b h : ℤ} {p : Peak} {w : List Peak} (hw : Legal a b h (p :: w)) :
    0 ≤ endpoint a b h [p] := by
  exact hw 1 (by simp)

theorem earlier_movable {a b h : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {c : ℕ × ℕ} {p q : Peak} (hq : 0 ≤ endpoint a b h [q])
    (hlt : before (pos c q) (pos c p)) : movable a b h p := by
  have hq1 := q.rises_pos
  have hq2 := q.falls_pos
  have hp := p.falls_pos
  have hlt' := (before_iff c q p).mp hlt
  unfold movable
  by_cases hd : 1 < p.falls
  · exact Or.inl hd
  have hqu : q.rises < p.rises := by omega
  have hqf : (1 : ℤ) ≤ q.falls := by omega
  have hqr : (q.rises : ℤ) ≤ (p.rises : ℤ) - 1 := by omega
  have hd' := mul_le_mul_of_nonneg_left hqf hb
  have hu' := mul_le_mul_of_nonneg_left hqr ha
  simp [endpoint, height] at hq
  exact Or.inr ⟨by omega, by linarith only [hd', hu', hq]⟩

theorem earlier_omits {c : ℕ × ℕ} {p q : Peak} {v : List Peak}
    (hp : min p.rises p.falls = 1) (hlt : before (pos c q) (pos c p)) :
    pos c p ∉ valleyCoords c (q :: v) := by
  intro hm
  by_cases hnil : v = []
  · simp [hnil, valleyCoords, endpoints] at hm
  rw [valleys_cons hnil, List.mem_cons] at hm
  rcases hm with he | he
  · rw [he] at hlt
    exact (irrefl_of before _ hlt)
  obtain ⟨t, ht, heq⟩ := List.mem_map.mp he
  obtain ⟨x, y, _, hx, hcount⟩ := (endpoints_mem_prefix (next c q)).mp
    ((List.dropLast_sublist _).subset ht)
  have heq' := toSigned_injective (show toSigned t = toSigned (next c p) from heq)
  have hlen := List.length_pos_iff.mpr hx
  have hu := length_le_rises x
  have hd := length_le_falls x
  have hq1 := q.rises_pos
  have hq2 := q.falls_pos
  rw [heq'] at hcount
  have he1 := congrArg Prod.fst hcount
  have he2 := congrArg Prod.snd hcount
  simp only [endCounts, next] at he1 he2
  omega

theorem facet_nonterminal {w v : List Peak} (hw : IsFacet w)
    (hu : rises w = rises v) (hd : falls w = falls v)
    (hlen : 1 < v.length) : 1 < w.length := by
  cases w with
  | nil =>
      have := length_le_rises v
      simp at hu
      omega
  | cons p w =>
      cases w with
      | cons _ _ => simp
      | nil =>
          have hm := hw p (by simp)
          have h1 := length_le_rises v
          have h2 := length_le_falls v
          simp at hu hd
          omega

theorem first_difference {a b h : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (c : ℕ × ℕ) {v w : List Peak}
    (hv : Legal a b h v) (hf : IsFacet v) (hw : IsFacet w)
    (hu : rises v = rises w) (hd : falls v = falls w)
    (hlex : List.Lex before (valleyCoords c v) (valleyCoords c w)) :
    ∃ e ∈ marks a b h c w, e ∉ valleyCoords c v := by
  induction w generalizing c h v with
  | nil => simp [valleyCoords, endpoints] at hlex
  | cons p w ih =>
      by_cases hn : w = []
      · simp [hn, valleyCoords, endpoints] at hlex
      have hn' : 1 < (p :: w).length := by simp [List.length_pos_iff.mpr hn]
      have hvlen := facet_nonterminal hf hu hd hn'
      cases v with
      | nil => simp at hvlen
      | cons q v =>
          have hvn : v ≠ [] := by intro he; simp [he] at hvlen
          rw [valleys_cons hn, valleys_cons hvn] at hlex
          rcases lex_heads hlex with hlt | ⟨hpos, hlt⟩
          ·
              refine ⟨pos c p, (marks_cons hn _).mpr
                (Or.inl ⟨rfl, earlier_movable ha hb (endpoint_pos hv) hlt⟩), ?_⟩
              exact earlier_omits (hw p (by simp)) hlt
          ·
              have he : q = p := pos_eq hpos
              subst q
              have h1 : rises v = rises w := by simpa using hu
              have h2 : falls v = falls w := by simpa using hd
              obtain ⟨e, he, hev⟩ := ih (next c p) (legal_tail hv) (facet_tail hf)
                (facet_tail hw) h1 h2 hlt
              refine ⟨e, (marks_cons hn _).mpr (Or.inr he), ?_⟩
              rw [valleys_cons hvn, List.mem_cons]
              rintro (rfl | hm)
              · exact pos_not_mem_tail c p w (marks_subset _ _ _ _ _ _ he)
              · exact hev hm

theorem legal_prefix {a b h : ℤ} {x y : List Peak}
    (hw : Legal a b h (x ++ y)) : Legal a b h x := by
  intro k hk
  simpa [List.take_append_of_le_length hk] using hw k (by simp; omega)

theorem legal_suffix {a b h : ℤ} {x y : List Peak}
    (hw : Legal a b h (x ++ y)) : Legal a b (endpoint a b h x) y := by
  intro k hk
  have htotal := hw (x.length + k) (by simp; omega)
  rwa [List.take_append, List.take_of_length_le (by omega),
    show x.length + k - x.length = k by omega, endpoint_append] at htotal

theorem legal_singleton {a b h : ℤ} (p : Peak)
    (hh : 0 ≤ h) (he : 0 ≤ endpoint a b h [p]) : Legal a b h [p] := by
  intro k hk
  cases k with
  | zero => simpa using hh
  | succ k =>
      have hz : k = 0 := by simp at hk; omega
      simpa [hz] using he

theorem legal_start {a b h : ℤ} {w : List Peak} (hw : Legal a b h w) : 0 ≤ h := by
  simpa using hw 0 (by simp)

theorem legal_end {a b h : ℤ} {w : List Peak} (hw : Legal a b h w) :
    0 ≤ endpoint a b h w := by simpa using hw w.length (by simp)

theorem facet_append {x y : List Peak} (hx : IsFacet x) (hy : IsFacet y) : IsFacet (x ++ y) := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact hx p hp
  · exact hy p hp

theorem endpoints_same {a b h : ℤ} {x y : List Peak}
    (hu : rises x = rises y) (hd : falls x = falls y) :
    endpoint a b h x = endpoint a b h y := by simp [endpoint, hu, hd]

theorem valley_append {c : ℕ × ℕ} {x y : List Peak} (hy : y ≠ []) :
    valleyCoords c (x ++ y) = boundaryCoords c x ++ valleyCoords (endCounts c x) y := by
  have hn : endpoints (endCounts c x) y ≠ [] := by
    intro he
    have hh := endpoints_length (endCounts c x) y
    simp [he] at hh
    exact hy (List.length_eq_zero_iff.mp hh.symm)
  unfold valleyCoords boundaryCoords
  rw [endpoints_append, List.dropLast_append_of_ne_nil hn, List.map_append]

theorem earlier_choice {a b h : ℤ} {c : ℕ × ℕ} {p q : Peak}
    (hb : 0 ≤ b) (hp : 0 ≤ endpoint a b h [p]) (hm : movable a b h p) :
    ∃ r : Peak, r.falls = 1 ∧ r.rises < p.rises + q.rises ∧
      r.falls < p.falls + q.falls ∧ 0 ≤ endpoint a b h [r] ∧ before (pos c r) (pos c p) := by
  have hp1 := p.rises_pos
  have hp2 := p.falls_pos
  have hq1 := q.rises_pos
  have hq2 := q.falls_pos
  rcases hm with hd | ⟨hu, hv⟩
  · let r : Peak := ⟨p.rises, 1, hp1, by decide⟩
    refine ⟨r, rfl, by change p.rises < p.rises + q.rises; omega,
      by change 1 < p.falls + q.falls; omega, ?_, ?_⟩
    · simp only [endpoint, height, rises_cons, falls_cons, rises_nil, falls_nil, Nat.add_zero] at hp ⊢
      change 0 ≤ h + a * (p.rises : ℤ) - b * (1 : ℤ)
      have hpb : (1 : ℤ) ≤ p.falls := by omega
      have hbd := mul_le_mul_of_nonneg_left hpb hb
      linarith only [hbd, hp]
    · apply (before_iff c r p).mpr
      exact Or.inl (by change p.rises + 1 < p.rises + p.falls; omega)
  · let r : Peak := ⟨p.rises - 1, 1, by omega, by decide⟩
    refine ⟨r, rfl, by change p.rises - 1 < p.rises + q.rises; omega,
      by change 1 < p.falls + q.falls; omega, ?_, ?_⟩
    · simp only [endpoint, height, rises_cons, falls_cons, rises_nil, falls_nil, Nat.add_zero]
      change 0 ≤ h + a * ((p.rises - 1 : ℕ) : ℤ) - b * (1 : ℤ)
      rw [Int.ofNat_sub (by omega)]
      norm_num
      linarith only [hv]
    · apply (before_iff c r p).mpr
      exact Or.inl (by change p.rises - 1 + 1 < p.rises + p.falls; omega)

theorem replace_head {a b h : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (c : ℕ × ℕ) (p q : Peak) (w : List Peak)
    (hw : Legal a b h (p :: q :: w)) (hf : IsFacet (p :: q :: w))
    (hm : movable a b h p) :
    ∃ z : List Peak, Legal a b h z ∧ IsFacet z ∧
      rises z = rises (p :: q :: w) ∧ falls z = falls (p :: q :: w) ∧
      List.Lex before (valleyCoords c z) (valleyCoords c (p :: q :: w)) ∧
      (∀ e ∈ valleyCoords (next c p) (q :: w), e ∈ valleyCoords c z) := by
  obtain ⟨r, hrf, hru, hrd, hre, hlt⟩ :=
    earlier_choice (a := a) (b := b) (h := h) (c := c) (p := p) (q := q) hb (endpoint_pos hw) hm
  let s : Peak := ⟨p.rises + q.rises - r.rises, p.falls + q.falls - r.falls,
    by omega, by omega⟩
  let m := r :: splitPeak s
  have hs1 : rises m = p.rises + q.rises := by
    simp [m, (splitPeak_counts s).1, s]; omega
  have hs2 : falls m = p.falls + q.falls := by
    simp [m, (splitPeak_counts s).2, s]; omega
  have hs : endpoint a b h m = endpoint a b h [p,q] :=
    endpoints_same (by simpa using hs1) (by simpa using hs2)
  have hc : endCounts c m = endCounts c [p,q] := by simp [endCounts, hs1, hs2]
  have hw' : Legal a b h ([p,q] ++ w) := hw
  have hq := legal_end (legal_prefix hw')
  have he : 0 ≤ height a b (endpoint a b h [r]) s.rises s.falls := by
    have hrep : endpoint a b h ([r] ++ [s]) = endpoint a b h [p,q] :=
      endpoints_same (by simp [s]; omega) (by simp [s]; omega)
    rw [endpoint_append] at hrep
    simpa [endpoint, height] using (show 0 ≤ endpoint a b (endpoint a b h [r]) [s] from hrep ▸ hq)
  have hsplit := splitPeak_legal ha hb hre s he
  have hl : Legal a b h m := legal_append (legal_singleton r (legal_start hw) hre) hsplit
  have hfacet : IsFacet m := by
    apply facet_append (x := [r]) (y := splitPeak s) _ (splitPeak_facet s)
    intro t ht
    have heq := List.mem_singleton.mp ht
    subst t
    have hrp := r.rises_pos
    have hmin : min r.rises 1 = 1 := min_eq_right (by omega)
    simpa [hrf] using hmin
  have hnon : splitPeak s ≠ [] := by
    have hrp := s.rises_pos
    have hfp := s.falls_pos
    intro he
    have hh := splitPeak_length s
    rw [he] at hh
    simp at hh
    omega
  have hlong : splitPeak s ++ w ≠ [] := by simp [hnon]
  refine ⟨m ++ w, legal_append hl (?_), facet_append hfacet (facet_tail (facet_tail hf)),
    ?_, ?_, ?_, ?_⟩
  · rw [hs]
    exact legal_suffix hw'
  · simp [hs1, Nat.add_assoc]
  · simp [hs2, Nat.add_assoc]
  · change List.Lex before (valleyCoords c (r :: (splitPeak s ++ w))) _
    rw [valleys_cons hlong, valleys_cons (by simp : q :: w ≠ [])]
    exact List.Lex.rel hlt
  · intro e he'
    by_cases hw0 : w = []
    · simp [hw0, valleyCoords, endpoints] at he'
    have hqv := valleys_cons (c := next c p) (p := q) hw0
    rw [hqv, List.mem_cons] at he'
    rw [valley_append hw0, hc, List.mem_append]
    have hqc : endCounts c [p,q] = next (next c p) q := by
      simp [endCounts, next, Nat.add_assoc]
    rcases he' with rfl | he'
    · exact Or.inl (List.mem_map.mpr
        ⟨endCounts c m, endCounts_mem_endpoints c (by simp [m]), by simp [pos, hc, hqc]⟩)
    · exact Or.inr (by simpa [hqc] using he')

theorem mark_witness {a b h : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (c : ℕ × ℕ) {w : List Peak} (hw : Legal a b h w) (hf : IsFacet w) {e : Position}
    (he : e ∈ marks a b h c w) :
    ∃ z : List Peak, Legal a b h z ∧ IsFacet z ∧
      rises z = rises w ∧ falls z = falls w ∧
      List.Lex before (valleyCoords c z) (valleyCoords c w) ∧
      (∀ t ∈ valleyCoords c w, t ≠ e → t ∈ valleyCoords c z) := by
  induction w generalizing c h with
  | nil => simp [marks] at he
  | cons p w ih =>
      cases w with
      | nil => simp [marks] at he
      | cons q w =>
          have hn : q :: w ≠ [] := by simp
          rcases (marks_cons hn e).mp he with ⟨rfl, hm⟩ | hm
          · obtain ⟨z, hzl, hzf, hzu, hzd, hzlt, hz⟩ := replace_head ha hb c p q w hw hf hm
            refine ⟨z, hzl, hzf, hzu, hzd, hzlt, ?_⟩
            intro t ht hd
            rw [valleys_cons hn, List.mem_cons] at ht
            exact hz t (ht.resolve_left hd)
          · obtain ⟨z, hzl, hzf, hzu, hzd, hzlt, hz⟩ :=
              ih (next c p) (legal_tail hw) (facet_tail hf) hm
            have hzne : z ≠ [] := by
              intro hzero
              have hp := q.rises_pos
              simp [hzero] at hzu
              omega
            refine ⟨p :: z, legal_append (legal_singleton p (legal_start hw) (endpoint_pos hw)) hzl,
              facet_append (x := [p]) (by simpa [IsFacet] using hf p (by simp)) hzf,
              by simp [hzu], by simp [hzd], ?_, ?_⟩
            · rw [valleys_cons hn, valleys_cons hzne]
              exact List.Lex.cons hzlt
            · intro t ht heq
              rw [valleys_cons hn, List.mem_cons] at ht
              rw [valleys_cons hzne, List.mem_cons]
              exact ht.imp_right (fun ht => hz t ht heq)

def Earlier {a b n : ℕ} (v w : RawRationalWord a b n) : Prop :=
  List.Lex before (rawValleys (0, 0) v.val) (rawValleys (0, 0) w.val)

def Restricted {a b n : ℕ} (w : RawRationalWord a b n) (e : Position) : Prop :=
  e ∈ ValleySet w ∧ ∃ z : RawRationalWord a b n, RawMaximal z ∧ Earlier z w ∧
    ∀ t ∈ ValleySet w, t ≠ e → t ∈ ValleySet z

theorem peak_facet_of_raw_maximal {a b n : ℕ} {w : RationalPeakWord a b n}
    (hw : RawMaximal (rawFromPeaks w)) : IsFacet w.val := by
  apply (maximal_face_iff w).mp
  intro z hz
  exact (raw_subset_iff z w).mp (hw (rawFromPeaks z) ((raw_subset_iff w z).mpr hz))

theorem earlier_raw_of_peaks {a b n : ℕ} (v w : RationalPeakWord a b n) :
    Earlier (rawFromPeaks v) (rawFromPeaks w) ↔
      List.Lex before (valleyCoords (0, 0) v.val) (valleyCoords (0, 0) w.val) := by
  simp [Earlier, rawFromPeaks, rawValleys_steps]

theorem mem_valley_set_iff {a b n : ℕ} (w : RationalPeakWord a b n) (e : Position) :
    e ∈ ValleySet (rawFromPeaks w) ↔ e ∈ valleyCoords (0, 0) w.val := by
  simp [ValleySet, rawFromPeaks, rawValleys_steps]

theorem restriction_iff_marks {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (w : RationalPeakWord a b n) (hf : IsFacet w.val) (e : Position) :
    Restricted (rawFromPeaks w) e ↔ e ∈ marks a b 0 (0, 0) w.val := by
  have ha0 : (0 : ℤ) ≤ a := by positivity
  have hb0 : (0 : ℤ) ≤ b := by positivity
  constructor
  · rintro ⟨_, z, hzf, hzlt, hz⟩
    obtain ⟨p, hp⟩ := source_words_have_peaks ha hb hn z
    have he : rawFromPeaks p = z := Subtype.ext hp
    rw [← he] at hzf hzlt hz
    obtain ⟨f, hmark, hmiss⟩ := first_difference ha0 hb0 (0, 0) p.property.2.2.2
      (peak_facet_of_raw_maximal hzf) hf (p.property.2.1.trans w.property.2.1.symm)
      (p.property.2.2.1.trans w.property.2.2.1.symm) ((earlier_raw_of_peaks p w).mp hzlt)
    have hfmem := marks_subset _ _ _ _ _ _ hmark
    have hfe : f = e := by
      by_contra hne
      exact hmiss ((mem_valley_set_iff p f).mp (hz f ((mem_valley_set_iff w f).mpr hfmem) hne))
    rwa [hfe] at hmark
  · intro he
    obtain ⟨z, hzl, hzf, hzu, hzd, hzlt, hz⟩ := mark_witness ha0 hb0 (0, 0) w.property.2.2.2 hf he
    have hzne : z ≠ [] := by
      intro hnil
      have hwr : 0 < rises w.val := lt_of_lt_of_le (List.length_pos_iff.mpr w.property.1)
        (length_le_rises w.val)
      simp [hnil] at hzu
      omega
    let p : RationalPeakWord a b n := ⟨z, hzne, hzu.trans w.property.2.1,
      hzd.trans w.property.2.2.1, hzl⟩
    refine ⟨(mem_valley_set_iff w e).mpr (marks_subset _ _ _ _ _ _ he), rawFromPeaks p, ?_,
      (earlier_raw_of_peaks p w).mpr hzlt, ?_⟩
    · exact raw_maximal_of_peak_maximal ha hb hn ((maximal_face_iff p).mpr hzf)
    · intro f hf' hne
      exact (mem_valley_set_iff p f).mpr (hz f ((mem_valley_set_iff w f).mp hf') hne)

theorem earlier_irrefl {a b n : ℕ} (v : RawRationalWord a b n) : ¬ Earlier v v := by
  intro hs
  exact asymm_of (List.Lex before) hs hs

theorem earlier_trans {a b n : ℕ} {v w u : RawRationalWord a b n}
    (hv : Earlier v w) (hw : Earlier w u) : Earlier v u := by
  exact List.lex_trans (fun h k => IsTrans.trans (r := before) _ _ _ h k) hv hw

theorem earlier_trichotomy {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (v w : RawRationalWord a b n) :
    Earlier v w ∨ v = w ∨ Earlier w v := by
  by_cases hv : Earlier v w
  · exact Or.inl hv
  by_cases hw : Earlier w v
  · exact Or.inr (Or.inr hw)
  have he := Std.Trichotomous.trichotomous (r := List.Lex before) _ _ hv hw
  exact Or.inr (Or.inl (raw_valley_injective ha hb hn (congrArg List.toFinset he)))

theorem raw_first_difference {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    {v w : RawRationalWord a b n} (hv : RawMaximal v) (hw : RawMaximal w) (hlt : Earlier v w) :
    ∃ e, Restricted w e ∧ e ∉ ValleySet v := by
  obtain ⟨vp, hvp⟩ := source_words_have_peaks ha hb hn v
  obtain ⟨wp, hwp⟩ := source_words_have_peaks ha hb hn w
  have hv' : rawFromPeaks vp = v := Subtype.ext hvp
  have hw' : rawFromPeaks wp = w := Subtype.ext hwp
  rw [← hv'] at hv hlt ⊢
  rw [← hw'] at hw hlt ⊢
  have hf := peak_facet_of_raw_maximal hw
  obtain ⟨e, hm, hmiss⟩ := first_difference (by positivity : (0 : ℤ) ≤ a)
    (by positivity : (0 : ℤ) ≤ b) (0, 0) vp.property.2.2.2
    (peak_facet_of_raw_maximal hv) hf (vp.property.2.1.trans wp.property.2.1.symm)
    (vp.property.2.2.1.trans wp.property.2.2.1.symm) ((earlier_raw_of_peaks vp wp).mp hlt)
  exact ⟨e, (restriction_iff_marks ha hb hn wp hf e).mpr hm,
    fun he => hmiss ((mem_valley_set_iff vp e).mp he)⟩

/-- Shelling with the actual signed position order of the source. -/
theorem source_shelling {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    {v w : RawRationalWord a b n} (hv : RawMaximal v) (hw : RawMaximal w) (hlt : Earlier v w) :
    ∃ (e : Position) (z : RawRationalWord a b n), RawMaximal z ∧ Earlier z w ∧
      e ∈ ValleySet w ∧ e ∉ ValleySet v ∧
      ValleySet z ∩ ValleySet w = (ValleySet w).erase e := by
  obtain ⟨e, ⟨he, z, hzf, hzlt, hz⟩, hev⟩ := raw_first_difference ha hb hn hv hw hlt
  have hez : e ∉ ValleySet z := by
    intro hm
    have hsub : ValleySet w ⊆ ValleySet z := by
      intro t ht
      by_cases h : t = e
      · simpa [h] using hm
      · exact hz t ht h
    have heq := raw_valley_injective ha hb hn (Finset.Subset.antisymm (hw z hsub) hsub)
    subst z
    exact earlier_irrefl w hzlt
  refine ⟨e, z, hzf, hzlt, he, hev, ?_⟩
  ext t
  simp only [Finset.mem_inter, Finset.mem_erase]
  exact ⟨fun ⟨htz, htw⟩ => ⟨fun h => hez (h ▸ htz), htw⟩,
    fun ⟨hte, htw⟩ => ⟨hz t htw hte, htw⟩⟩

end RationalDyckRestriction

#print axioms RationalDyckRestriction.first_difference
#print axioms RationalDyckRestriction.restriction_iff_marks
#print axioms RationalDyckRestriction.source_shelling
