import Mathlib

namespace TankosicWeight

def stepColumn (x : ℕ) (raise : Bool) : ℕ := if raise then x + 1 else x

def edgeWeight (t x : ℕ) (raise : Bool) : ℚ := if raise then 1 else t + x

def pathWeight (t x : ℕ) : List Bool → ℚ
  | [] => 1
  | a :: s => edgeWeight t x a * pathWeight (t + 1) (stepColumn x a) s

def endpoint (x : ℕ) : List Bool → ℕ
  | [] => x
  | a :: s => endpoint (stepColumn x a) s

def Guarded : ℕ → ℕ → List Bool → List Bool → Prop
  | x, y, [], [] => x < y
  | x, y, a :: s, b :: u => x < y ∧ Guarded (stepColumn x a) (stepColumn y b) s u
  | _, _, _, _ => False

theorem guard_here {x y : ℕ} {s u : List Bool} (h : Guarded x y s u) : x < y := by
  cases s <;> cases u <;> simp_all [Guarded]

theorem guard_end {x y : ℕ} {s u : List Bool} (h : Guarded x y s u) :
    endpoint x s < endpoint y u := by
  induction s generalizing x y u with
  | nil =>
      cases u with
      | nil => exact h
      | cons b u => exact False.elim h
  | cons a s ih =>
      cases u with
      | nil => exact False.elim h
      | cons b u => exact ih (u := u) h.2

def rate (t x : ℕ) : ℚ :=
  ((t : ℚ) + x + 1) / ((t : ℚ) + x)

private theorem rate_pos (t x : ℕ) (ht : 0 < t) : 0 < rate t x := by
  unfold rate
  positivity

theorem rate_gt_one (t x : ℕ) (ht : 0 < t) : 1 < rate t x := by
  unfold rate
  rw [lt_div_iff₀ (by positivity : 0 < (t : ℚ) + x)]
  linarith

private theorem rate_desc (t x : ℕ) (a : Bool) (ht : 0 < t) :
    rate (t+1) (stepColumn x a) ≤ rate t x := by
  unfold rate
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  cases a <;> simp [stepColumn] <;> linarith

theorem pathWeight_pos (t x : ℕ) (ht : 0 < t) (s : List Bool) : 0 < pathWeight t x s := by
  induction s generalizing t x with
  | nil => simp [pathWeight]
  | cons a s ih =>
      have hs := ih (t+1) (stepColumn x a) (by omega)
      cases a <;> simp [pathWeight, edgeWeight, stepColumn] at hs ⊢ <;> positivity

private theorem reflect_step {y : ℕ} (hy : 0 < y) (b : Bool) :
    stepColumn (y-1) b = stepColumn y b - 1 := by
  cases b <;> simp [stepColumn]
  omega

private theorem raise_shift (x : ℕ) (a : Bool) :
    stepColumn (x+1) a = stepColumn x a + 1 := by
  cases a <;> simp [stepColumn, Nat.add_assoc]

private theorem step_weight {t x y : ℕ} (ht : 0 < t) (hxy : x < y) (a b : Bool)
    (next : stepColumn x a < stepColumn y b) :
    (edgeWeight t (y-1) b * edgeWeight t (x+1) a) *
        rate t x ^ (y-x-1) ≥
    (edgeWeight t x a * edgeWeight t y b) *
        rate t x ^ (stepColumn y b - stepColumn x a - 1) := by
  cases a <;> cases b
  · have he : stepColumn y false - stepColumn x false - 1 = y-x-1 := by simp [stepColumn]
    rw [he]
    apply mul_le_mul_of_nonneg_right _ (le_of_lt (pow_pos (rate_pos t x ht) _))
    have hy : 1 ≤ y := by omega
    simp [edgeWeight, Nat.cast_sub hy]
    have hxy' : (x : ℚ) + 1 ≤ y := by exact_mod_cast (show x + 1 ≤ y by omega)
    nlinarith
  · have he : stepColumn y true - stepColumn x false - 1 = (y-x-1)+1 := by
      simp [stepColumn]; omega
    rw [he, pow_succ]
    simp [edgeWeight, rate, div_eq_mul_inv]
    have htx : (t : ℚ) + x ≠ 0 := by positivity
    field_simp
    ring_nf
    exact le_rfl
  · have hlast : stepColumn y false - stepColumn x true - 1 ≤ y-x-1 := by
      simp [stepColumn]; omega
    have hy : 1 ≤ y := by omega
    have hnext : x + 1 < y := next
    have he : y-x-1 = (stepColumn y false - stepColumn x true - 1)+1 := by
      simp [stepColumn]; omega
    nth_rw 1 [he]
    rw [pow_succ]
    simp [edgeWeight, Nat.cast_sub hy]
    have hrat : (t : ℚ) + y ≤ ((t : ℚ) + y - 1) * rate t x := by
      unfold rate
      have htx : 0 < (t : ℚ) + x := by positivity
      field_simp
      have hxy' : (x : ℚ) + 1 ≤ y := by exact_mod_cast (show x + 1 ≤ y by omega)
      nlinarith
    have hh := mul_le_mul_of_nonneg_right hrat
      (le_of_lt (pow_pos (rate_pos t x ht) (y - (x+1) - 1)))
    have hsum : (t : ℚ) + (↑y - 1) = (t : ℚ) + y - 1 := by ring
    rw [hsum]
    simpa [stepColumn, mul_assoc, mul_comm, mul_left_comm] using hh
  · have he : stepColumn y true - stepColumn x true - 1 = y-x-1 := by
      simp [stepColumn]
    simp [edgeWeight, he]


/-- The shifted exchange gains at least the decreasing rate to the power
of the final excess gap over the initial excess gap. The initial gap need
only be positive. Starting with gap one makes the initial factor one. -/
theorem weighted_suffix {t x y : ℕ} {s u : List Bool} (ht : 0 < t)
    (h : Guarded x y s u) :
    (pathWeight t (y-1) u * pathWeight t (x+1) s) * rate t x ^ (y-x-1) ≥
      (pathWeight t x s * pathWeight t y u) *
        rate (t+s.length) (endpoint x s) ^ (endpoint y u - endpoint x s - 1) := by
  induction s generalizing t x y u with
  | nil =>
      cases u with
      | nil => simp [endpoint, pathWeight]
      | cons b u => exact False.elim h
  | cons a s ih =>
      cases u with
      | nil => exact False.elim h
      | cons b u =>
          obtain ⟨hxy, hnext⟩ := h
          let X := stepColumn x a
          let Y := stepColumn y b
          let A := edgeWeight t (y-1) b * edgeWeight t (x+1) a
          let B := edgeWeight t x a * edgeWeight t y b
          let C := pathWeight (t+1) (Y-1) u * pathWeight (t+1) (X+1) s
          let D := pathWeight (t+1) X s * pathWeight (t+1) Y u
          let R := rate t x
          let Q := rate (t+1) X
          let E := rate ((t+1)+s.length) (endpoint X s) ^
            (endpoint Y u - endpoint X s - 1)
          have hs : C * Q ^ (Y-X-1) ≥ D * E := ih (by omega) hnext
          have hw : A * R ^ (y-x-1) ≥ B * R ^ (Y-X-1) :=
            step_weight ht hxy a b (guard_here hnext)
          have hq : Q ≤ R := rate_desc t x a ht
          have hqpos : 0 < Q := rate_pos _ _ (by omega)
          have hC : 0 ≤ C := mul_nonneg (le_of_lt (pathWeight_pos _ _ (by omega) _))
            (le_of_lt (pathWeight_pos _ _ (by omega) _))
          have hB : 0 ≤ B := by
            dsimp [B]
            cases a <;> cases b <;> simp [edgeWeight] <;> positivity
          have splitBound : D * E ≤ C * R ^ (Y-X-1) :=
            hs.trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (le_of_lt hqpos) hq _) hC)
          have hmul := mul_le_mul_of_nonneg_right hw hC
          have hmul' := mul_le_mul_of_nonneg_left splitBound hB
          have hshift₁ : stepColumn (y-1) b = Y-1 :=
            reflect_step (by omega) b
          have hshift₂ : stepColumn (x+1) a = X+1 := raise_shift x a
          have htlen : t + (a :: s).length = t+1+s.length := by simp; omega
          simp only [pathWeight, hshift₁, hshift₂, endpoint, htlen]
          have comb : B * (D * E) ≤ (A * C) * R ^ (y-x-1) := by
            calc
              _ ≤ B * (C * R ^ (Y-X-1)) := hmul'
              _ = (B * R ^ (Y-X-1)) * C := by ring
              _ ≤ (A * R ^ (y-x-1)) * C := hmul
              _ = _ := by ring
          simpa only [A, B, C, D, E, R, X, Y, mul_assoc, mul_left_comm, mul_comm] using comb

theorem strict_suffix {t x y : ℕ} {s u : List Bool} (ht : 0 < t)
    (h : Guarded x y s u) (hStart : y = x+1)
    (hEnd : endpoint y u = endpoint x s + 2) :
    pathWeight t x s * pathWeight t y u <
      pathWeight t (y-1) u * pathWeight t (x+1) s := by
  have hw := weighted_suffix ht h
  have h0 : y-x-1 = 0 := by omega
  have h1 : endpoint y u - endpoint x s - 1 = 1 := by omega
  rw [h0, h1, pow_zero, pow_one, mul_one] at hw
  have hp := mul_pos (pathWeight_pos t x ht s) (pathWeight_pos t y ht u)
  have hr := rate_gt_one (t + s.length) (endpoint x s) (by omega)
  have hb := mul_lt_mul_of_pos_left hr hp
  rw [mul_one] at hb
  exact hb.trans_le hw

end TankosicWeight

#print axioms TankosicWeight.strict_suffix
