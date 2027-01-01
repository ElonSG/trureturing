import TankosicWeight

namespace TankosicPaths

open TankosicWeight

/-! The last-adjacent suffix exchange is the lattice-path injection in
Shankar, arXiv:2508.12467v1, §3.2, attributed there to Sagan's method.
This module uses the smaller endpoint as the first path. -/

def Far : ℕ → ℕ → List Bool → List Bool → Prop
  | x, y, [], [] => x+1 < y
  | x, y, a :: s, b :: u => x+1 < y ∧ Far (stepColumn x a) (stepColumn y b) s u
  | _, _, _, _ => False

def FarAfter : ℕ → ℕ → List Bool → List Bool → Prop
  | _, _, [], [] => True
  | x, y, a :: s, b :: u => Far (stepColumn x a) (stepColumn y b) s u
  | _, _, _, _ => False

theorem Far.here {x y : ℕ} {s u : List Bool} (h : Far x y s u) : x+1 < y := by
  cases s <;> cases u <;> simp_all [Far]

theorem Far.guarded {x y : ℕ} {s u : List Bool} (h : Far x y s u) :
    Guarded x y s u := by
  induction s generalizing x y u with
  | nil =>
      cases u with
      | nil => simp_all [Far, Guarded]; omega
      | cons b u => exact h
  | cons a s ih =>
      cases u with
      | nil => exact h
      | cons b u =>
          exact ⟨by have := h.1; omega, ih (u := u) h.2⟩

@[simp] theorem endpoint_append (x : ℕ) (s u : List Bool) :
    endpoint x (s ++ u) = endpoint (endpoint x s) u := by
  induction s generalizing x with
  | nil => rfl
  | cons b s ih => exact ih _

theorem endpoint_shift (x : ℕ) (s : List Bool) :
    endpoint (x+1) s = endpoint x s + 1 := by
  induction s generalizing x with
  | nil => rfl
  | cons a s ih =>
      have he : stepColumn (x+1) a = stepColumn x a + 1 := by
        cases a <;> simp [stepColumn, Nat.add_assoc]
      simp only [endpoint, he, ih]

theorem Far.take {x y : ℕ} {s u : List Bool} (h : Far x y s u) (j : ℕ) :
    endpoint x (s.take j) + 1 < endpoint y (u.take j) := by
  induction j generalizing x y s u with
  | zero => simpa [endpoint] using h.here
  | succ j ih =>
      cases s with
      | nil =>
          cases u with
          | nil => exact h
          | cons _ _ => exact False.elim h
      | cons a s =>
          cases u with
          | nil => exact False.elim h
          | cons b u => exact ih h.2

private theorem FarAfter.take {x y : ℕ} {s u : List Bool} (h : FarAfter x y s u)
    {j : ℕ} (hj : 0 < j) (hs : j ≤ s.length) :
    endpoint x (s.take j) + 1 < endpoint y (u.take j) := by
  cases s with
  | nil => simp at hs; omega
  | cons a s =>
      cases u with
      | nil => exact False.elim h
      | cons b u =>
          obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
          exact Far.take h j

def Split (x y : ℕ) (s u : List Bool) :=
  ∃ a b c d : List Bool,
    s = a ++ c ∧ u = b ++ d ∧ a.length = b.length ∧
    endpoint y b = endpoint x a + 1 ∧ FarAfter (endpoint x a) (endpoint y b) c d

theorem split_or_far {x y : ℕ} {s u : List Bool}
    (hlen : s.length = u.length) (hend : endpoint y u = endpoint x s + 2) :
    Split x y s u ∨ Far x y s u := by
  induction s generalizing x y u with
  | nil =>
      have hu : u = [] := List.length_eq_zero_iff.mp (by simpa using hlen.symm)
      subst u
      exact Or.inr (by simp [endpoint] at hend; show x+1 < y; omega)
  | cons a s ih =>
      cases u with
      | nil => simp at hlen
      | cons b u =>
          have hh : s.length = u.length := by simpa using hlen
          rcases ih hh hend with hsplit | hfar
          · obtain ⟨p, q, c, d, hp, hq, hl, he, hf⟩ := hsplit
            exact Or.inl ⟨a::p, b::q, c, d,
              by simp [hp], by simp [hq], by simp [hl], he, hf⟩
          · by_cases hxy : x+1 < y
            · exact Or.inr ⟨hxy, hfar⟩
            · have hf := hfar.here
              have hstep : y = x+1 := by
                cases a <;> cases b <;> simp [stepColumn] at hf <;> omega
              exact Or.inl ⟨[], [], a::s, b::u, rfl, rfl, rfl, hstep, hfar⟩

def Exchange (r : ℕ) (s u v w : List Bool) :=
  ∃ a b c d : List Bool,
    s = a ++ c ∧ u = b ++ d ∧ v = a ++ d ∧ w = b ++ c ∧
    a.length = b.length ∧ c.length = d.length ∧
    endpoint r b = endpoint r a + 1 ∧
    FarAfter (endpoint r a) (endpoint r b) c d

theorem exchange_exists {r : ℕ} {s u : List Bool}
    (hlen : s.length = u.length) (hend : endpoint r u = endpoint r s + 2) :
    ∃ v w : List Bool, Exchange r s u v w := by
  rcases split_or_far hlen hend with h | h
  · obtain ⟨a,b,c,d,ha,hb,hpre,he,hfar⟩ := h
    have hcd : c.length = d.length := by
      rw [ha, hb, List.length_append, List.length_append, hpre] at hlen
      omega
    exact ⟨a++d,b++c,a,b,c,d,ha,hb,rfl,rfl,hpre,hcd,he,hfar⟩
  · have := h.here
    omega

private theorem boundary_marker (r : ℕ) {a b c d : List Bool} (hlen : a.length = b.length)
    (he : endpoint r b = endpoint r a + 1) :
    endpoint r ((b++c).take a.length) = endpoint r ((a++d).take a.length) + 1 := by
  rw [List.take_append_of_le_length le_rfl, List.take_length, hlen,
    List.take_append_of_le_length le_rfl, List.take_length]
  exact he

private theorem later_not_marker (r : ℕ) {a b c d : List Bool} (hlen : a.length = b.length)
    (he : endpoint r b = endpoint r a + 1) (hc : c.length = d.length)
    (hfar : FarAfter (endpoint r a) (endpoint r b) c d)
    {i : ℕ} (hi : a.length < i) (hsize : i ≤ (a++d).length) :
    endpoint r ((b++c).take i) ≠ endpoint r ((a++d).take i) + 1 := by
  have hb : b.length ≤ i := hlen ▸ (Nat.le_of_lt hi)
  have hp : 0 < i - a.length := by omega
  have htake : i - a.length ≤ c.length := by simpa [List.length_append, hc] using
    (show i - a.length ≤ d.length by simp [List.length_append] at hsize; omega)
  have hf := hfar.take hp htake
  rw [List.take_append, List.take_append,
    List.take_of_length_le (Nat.le_of_lt hi), List.take_of_length_le hb,
    ← hlen, endpoint_append, endpoint_append]
  rw [he, endpoint_shift] at hf ⊢
  omega

/-- The exchanged pair recovers its original pair from its last adjacent row. -/
theorem exchange_injective {r : ℕ} {s u s' u' v w : List Bool}
    (h : Exchange r s u v w) (h' : Exchange r s' u' v w) :
    s = s' ∧ u = u' := by
  obtain ⟨a,b,c,d,hs,hu,hv,hw,hlen,hcd,he,hfar⟩ := h
  obtain ⟨a',b',c',d',hs',hu',hv',hw',hlen',hcd',he',hfar'⟩ := h'
  have ha : a.length = a'.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm := boundary_marker r (c := c') (d := d') hlen' he'
      rw [← hv', ← hw', hv, hw] at hm
      have hsize : a'.length ≤ (a++d).length := by rw [← hv, hv']; simp
      exact later_not_marker r hlen he hcd hfar hlt hsize hm
    · have hm := boundary_marker r (c := c) (d := d) hlen he
      rw [← hv, ← hw, hv', hw'] at hm
      have hsize : a.length ≤ (a'++d').length := by rw [← hv', hv]; simp
      exact later_not_marker r hlen' he' hcd' hfar' hgt hsize hm
  have hb : b.length = b'.length := hlen.symm.trans (ha.trans hlen')
  have hvv : a++d = a'++d' := hv.symm.trans hv'
  have hww : b++c = b'++c' := hw.symm.trans hw'
  have haeq : a = a' := by
    have hh := congrArg (fun p : List Bool => p.take a.length) hvv
    simpa [List.take_append_of_le_length le_rfl, ha] using hh
  have hbeq : b = b' := by
    have hh := congrArg (fun p : List Bool => p.take b.length) hww
    simpa [List.take_append_of_le_length le_rfl, hb] using hh
  rw [haeq] at hvv
  rw [hbeq] at hww
  exact ⟨by rw [hs, hs', haeq, List.append_cancel_left hww],
    by rw [hu, hu', hbeq, List.append_cancel_left hvv]⟩


#print axioms TankosicPaths.exchange_injective

theorem pathWeight_append (t x : ℕ) (s u : List Bool) :
    pathWeight t x (s ++ u) =
      pathWeight t x s * pathWeight (t + s.length) (endpoint x s) u := by
  induction s generalizing t x with
  | nil => simp [pathWeight, endpoint]
  | cons a s ih =>
      simp only [List.cons_append, pathWeight, endpoint, List.length_cons, ih, mul_assoc]
      rw [show t + 1 + s.length = t + (s.length+1) by omega]

theorem exchange_strict {r t : ℕ} {s u v w : List Bool} (ht : 0 < t)
    (hend : endpoint r u = endpoint r s + 2) (h : Exchange r s u v w) :
    pathWeight t r s * pathWeight t r u < pathWeight t r v * pathWeight t r w := by
  obtain ⟨a,b,c,d,hs,hu,hv,hw,hlen,hcd,he,hfar⟩ := h
  have hg : Guarded (endpoint r a) (endpoint r b) c d := by
    cases c with
    | nil =>
        have hd : d = [] := List.length_eq_zero_iff.mp (by simpa using hcd.symm)
        subst d
        show endpoint r a < endpoint r b
        omega
    | cons x c =>
        cases d with
        | nil => simp at hcd
        | cons y d =>
            exact ⟨by omega, Far.guarded hfar⟩
  have hend' : endpoint (endpoint r b) d = endpoint (endpoint r a) c + 2 := by
    simpa [hs, hu] using hend
  have hwgt := strict_suffix (t := t + a.length) (by omega) hg he hend'
  have hpres := mul_pos (pathWeight_pos t r ht a) (pathWeight_pos t r ht b)
  have hprod := mul_lt_mul_of_pos_left hwgt hpres
  have hz : endpoint r b - 1 = endpoint r a := by omega
  rw [hz, ← he] at hprod
  rw [hs, hu, hv, hw]
  simp only [pathWeight_append, ← hlen]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hprod

theorem exchange_balances {r : ℕ} {s u v w : List Bool}
    (hend : endpoint r u = endpoint r s + 2) (h : Exchange r s u v w) :
    endpoint r v = endpoint r s + 1 ∧ endpoint r w = endpoint r s + 1 := by
  obtain ⟨a,b,c,d,hs,hu,hv,hw,_,_,he,_⟩ := h
  rw [hs, hv, hw]
  simp only [endpoint_append] at hend ⊢
  rw [hs, hu, endpoint_append, endpoint_append] at hend
  rw [he, endpoint_shift] at hend
  constructor
  · omega
  · rw [he, endpoint_shift]

end TankosicPaths

#print axioms TankosicPaths.exchange_strict
#print axioms TankosicPaths.exchange_balances
