import TankosicPaths

namespace TankosicCounts

open TankosicWeight TankosicPaths Finset
open scoped BigOperators

def allPaths : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n+1 => (allPaths n).image (fun s => s ++ [false]) ∪ (allPaths n).image (fun s => s ++ [true])

private theorem exists_append_singleton {s : List Bool} (h : s ≠ []) :
    ∃ t a, s = t ++ [a] := by
  cases e : s.getLast? with
  | none => exact (h (List.getLast?_eq_none_iff.mp e)).elim
  | some a =>
      obtain ⟨t, he⟩ := List.getLast?_eq_some_iff.mp e
      exact ⟨t, a, he⟩

@[simp] theorem mem_allPaths {n : ℕ} {s : List Bool} :
    s ∈ allPaths n ↔ s.length = n := by
  induction n generalizing s with
  | zero => simp [allPaths]
  | succ n ih =>
      rw [allPaths, mem_union, mem_image, mem_image]
      constructor
      · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) <;> simp [ih.mp ht]
      · intro hs
        have hne : s ≠ [] := by intro h; subst s; simp at hs
        obtain ⟨t, a, rfl⟩ := exists_append_singleton hne
        have hlen : t.length = n := by simpa using hs
        cases a
        · exact Or.inl ⟨t, ih.mpr hlen, rfl⟩
        · exact Or.inr ⟨t, ih.mpr hlen, rfl⟩

def lane (r m k : ℕ) : Finset (List Bool) := (allPaths m).filter (fun s => endpoint r s = k)

@[simp] theorem mem_lane {r m k : ℕ} {s : List Bool} :
    s ∈ lane r m k ↔ s.length = m ∧ endpoint r s = k := by
  simp [lane]

def row (l r m k : ℕ) : ℚ := ∑ s ∈ lane r m k, pathWeight r r s ^ l

private theorem edge_nonneg (t x : ℕ) (a : Bool) : 0 ≤ edgeWeight t x a := by
  unfold edgeWeight
  split <;> positivity

theorem pathWeight_nonneg (t x : ℕ) (s : List Bool) : 0 ≤ pathWeight t x s := by
  induction s generalizing t x with
  | nil => simp [pathWeight]
  | cons a s ih => exact mul_nonneg (edge_nonneg t x a) (ih _ _)

private theorem endpoint_replicate_true (r n : ℕ) :
    endpoint r (List.replicate n true) = r+n := by
  induction n generalizing r with
  | zero => simp [endpoint]
  | succ n ih =>
      simp only [List.replicate_succ, endpoint, stepColumn, ite_true, ih]
      omega

private theorem endpoint_replicate_false (r n : ℕ) :
    endpoint r (List.replicate n false) = r := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ, endpoint, stepColumn] using ih

theorem lane_nonempty {r m k : ℕ} (hlo : r ≤ k) (hhi : k ≤ r+m) :
    (lane r m k).Nonempty := by
  refine ⟨List.replicate (k-r) true ++ List.replicate (m-(k-r)) false, mem_lane.mpr ⟨?_, ?_⟩⟩
  · simp only [List.length_append, List.length_replicate]
    omega
  · rw [endpoint_append, endpoint_replicate_true, endpoint_replicate_false]
    omega

theorem row_zero (l r k : ℕ) : row l r 0 k = if r = k then 1 else 0 := by
  classical
  by_cases h : r = k
  · simp [row, lane, allPaths, filter_singleton, h, endpoint, pathWeight]
  · simp [row, lane, allPaths, filter_singleton, h, endpoint]

theorem row_succ {l r m k : ℕ} (hk : 0 < k) :
    row l r (m+1) k = ((r+m+k : ℕ) : ℚ)^l * row l r m k + row l r m (k-1) := by
  classical
  let f (s : List Bool) := s ++ [false]
  let g (s : List Bool) := s ++ [true]
  have disjointL : Disjoint ((lane r m k).image f) ((lane r m (k-1)).image g) := by
    rw [disjoint_left]
    intro s hs ht
    obtain ⟨a, _, ha⟩ := mem_image.mp hs
    obtain ⟨b, _, hb⟩ := mem_image.mp ht
    have he := congrArg List.getLast? (ha.trans hb.symm)
    simp [f, g] at he
  have hsplit : lane r (m+1) k = (lane r m k).image f ∪ (lane r m (k-1)).image g := by
    ext s
    simp only [mem_lane, mem_union, mem_image]
    constructor
    · rintro ⟨hlen, he⟩
      have hne : s ≠ [] := by intro h; subst s; simp at hlen
      obtain ⟨p, a, rfl⟩ := exists_append_singleton hne
      have hp : p.length = m := by simpa using hlen
      rw [endpoint_append] at he
      cases a
      · exact Or.inl ⟨p, ⟨hp, he⟩, rfl⟩
      · refine Or.inr ⟨p, ⟨hp, ?_⟩, rfl⟩
        simp [endpoint, stepColumn] at he
        omega
    · rintro (⟨p, ⟨h, he⟩, rfl⟩ | ⟨p, ⟨h, he⟩, rfl⟩)
      · simp [f, h, endpoint_append, endpoint, stepColumn, he]
      · simp [g, h, endpoint_append, endpoint, stepColumn, he, Nat.sub_add_cancel hk]
  have hf : Function.Injective f := by
    intro a b h
    exact List.append_cancel_right h
  have hg : Function.Injective g := by
    intro a b h
    exact List.append_cancel_right h
  rw [row, hsplit, sum_union disjointL, sum_image (g := f) (fun _ _ _ _ h => hf h),
    sum_image (g := g) (fun _ _ _ _ h => hg h)]
  congr 1
  · rw [row, mul_sum]
    apply sum_congr rfl
    intro s hs
    obtain ⟨hs, he⟩ := mem_lane.mp hs
    simp only [f, pathWeight_append, hs, he, pathWeight, edgeWeight, mul_one, mul_pow]
    push_cast
    ring
  · apply sum_congr rfl
    intro s _
    simp [g, pathWeight_append, pathWeight, edgeWeight]

theorem strict_log_concavity {l r m k : ℕ} (hl : 0 < l) (hr : 0 < r)
    (hlo : r < k) (hhi : k < r+m) :
    row l r m (k-1) * row l r m (k+1) < row l r m k * row l r m k := by
  classical
  let U := lane r m (k-1) ×ˢ lane r m (k+1)
  let V := lane r m k ×ˢ lane r m k
  let wt (p : List Bool × List Bool) := pathWeight r r p.1 ^ l * pathWeight r r p.2 ^ l
  have hex (p : {p // p ∈ U}) : ∃ v w, Exchange r p.val.1 p.val.2 v w := by
    obtain ⟨hL, hR⟩ := mem_product.mp p.property
    exact exchange_exists ((mem_lane.mp hL).1.trans (mem_lane.mp hR).1.symm)
      (by rw [(mem_lane.mp hL).2, (mem_lane.mp hR).2]; omega)
  let move (p : {p // p ∈ U}) : List Bool × List Bool := ⟨(hex p).choose, (hex p).choose_spec.choose⟩
  have hmove (p : {p // p ∈ U}) : Exchange r p.val.1 p.val.2 (move p).1 (move p).2 :=
    (hex p).choose_spec.choose_spec
  have hinj : Function.Injective move := by
    intro p q h
    have h' := hmove q
    rw [← h] at h'
    obtain ⟨hp,hq⟩ := exchange_injective (hmove p) h'
    exact Subtype.ext (Prod.ext hp hq)
  have hinto (p : {p // p ∈ U}) : move p ∈ V := by
    obtain ⟨hL, hR⟩ := mem_product.mp p.property
    have hf := hmove p
    obtain ⟨hv, hw⟩ := exchange_balances (by
      rw [(mem_lane.mp hL).2, (mem_lane.mp hR).2]; omega) hf
    obtain ⟨a,b,c,d,ha,hb,hv',hw',hab,hcd,_,_⟩ := hf
    have hlenS := (mem_lane.mp hL).1
    have hlenU := (mem_lane.mp hR).1
    rw [ha, List.length_append, hcd] at hlenS
    rw [hb, List.length_append, ← hcd] at hlenU
    have hc : endpoint r p.val.1 + 1 = k := by rw [(mem_lane.mp hL).2]; omega
    exact mem_product.mpr ⟨mem_lane.mpr ⟨by rw [hv', List.length_append]; exact hlenS, hv.trans hc⟩,
      mem_lane.mpr ⟨by rw [hw', List.length_append]; exact hlenU, hw.trans hc⟩⟩
  have hwt (p : {p // p ∈ U}) : wt p.val < wt (move p) := by
    obtain ⟨hL,hR⟩ := mem_product.mp p.property
    have hp := exchange_strict hr (by rw [(mem_lane.mp hL).2, (mem_lane.mp hR).2]; omega)
      (hmove p)
    simpa only [wt, mul_pow] using pow_lt_pow_left₀
      hp (mul_nonneg (pathWeight_nonneg _ _ _) (pathWeight_nonneg _ _ _)) (by omega : l ≠ 0)
  have hne : U.Nonempty := nonempty_product.mpr
    ⟨lane_nonempty (by omega) (by omega), lane_nonempty (by omega) (by omega)⟩
  let imageSet := U.attach.image move
  have hsub : imageSet ⊆ V := by
    intro v hv
    obtain ⟨p,_,rfl⟩ := mem_image.mp hv
    exact hinto p
  calc
    _ = ∑ p ∈ U, wt p := by
      rw [row, row, sum_product]
      simp_rw [wt, ← mul_sum]
      rw [← sum_mul]
    _ = ∑ p ∈ U.attach, wt p.val := by rw [sum_attach]
    _ < ∑ p ∈ U.attach, wt (move p) := by
      apply sum_lt_sum_of_nonempty
      · exact attach_nonempty_iff.mpr hne
      · exact fun p _ => hwt p
    _ = ∑ p ∈ imageSet, wt p := by
      change _ = ∑ p ∈ U.attach.image move, wt p
      rw [sum_image (fun _ _ _ _ h => hinj h)]
    _ ≤ ∑ p ∈ V, wt p := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro p _ _
      exact mul_nonneg (pow_nonneg (pathWeight_nonneg _ _ _) _) (pow_nonneg (pathWeight_nonneg _ _ _) _)
    _ = _ := by
      simp only [row, V, sum_product]
      simp_rw [wt, ← mul_sum]
      rw [← sum_mul]

end TankosicCounts

#print axioms TankosicCounts.row_succ
#print axioms TankosicCounts.strict_log_concavity
