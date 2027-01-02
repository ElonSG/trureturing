import Mathlib

namespace Threshold

/-- An arm at X=10+3^(2*j+1)z contributes either an even exponent, or 2*j+1. -/
def armExponent (j l : ℕ) : ℕ := min (2*(l-1)) (2*j+1)

def leafExponent (j b : ℕ) : ℕ :=
  if b ≤ j then 2 else if b = j+1 then 1 else 0

theorem armParity (j l : ℕ) : armExponent j l % 2 = if j+1 < l then 1 else 0 := by
  unfold armExponent
  split
  · rw [min_eq_right (by omega)]
    omega
  · rw [min_eq_left (by omega)]
    omega

theorem crossing (j a b : ℕ) (h : a < b) :
    (armExponent j a + armExponent j b + leafExponent j b)%2 =
      if a ≤ j+1 ∧ j+1 ≤ b then 1 else 0 := by
  have h₁ := armParity j a
  have h₂ := armParity j b
  unfold leafExponent
  split_ifs at h₁ h₂ ⊢ <;> omega

/-- Each pair is recorded in increasing order. -/
def contributes (j : ℕ) (p : ℕ × ℕ) : ℕ :=
  if p.1 ≤ j+1 ∧ j+1 ≤ p.2 then 1 else 0

def total (j : ℕ) (pairs : List (ℕ × ℕ)) (singles : List ℕ) : ℕ :=
  (pairs.map (fun p => armExponent j p.1 + armExponent j p.2 + leafExponent j p.2)).sum +
  (singles.map (armExponent j)).sum

theorem parity (j : ℕ) (pairs : List (ℕ × ℕ)) (singles : List ℕ)
    (h : ∀ p ∈ pairs, p.1 < p.2) :
    total j pairs singles % 2 =
      ((pairs.map (contributes j)).sum + (singles.filter (fun l => decide (j+1 < l))).length)%2 := by
  have hs : (singles.map (armExponent j)).sum%2 =
      (singles.filter (fun l => decide (j+1 < l))).length%2 := by
    induction singles with
    | nil => simp
    | cons l s ih =>
      rw [List.map_cons,List.sum_cons,List.filter_cons]
      have hl := armParity j l
      by_cases h' : j+1 < l
      · simp [h'] at hl ⊢; omega
      · simp [h'] at hl ⊢; omega
  unfold total
  induction pairs with
  | nil => simpa using hs
  | cons p ps ih =>
    have hp := crossing j p.1 p.2 (h p (by simp))
    have ht := ih (fun x hx => h x (by simp [hx]))
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,contributes]
    omega

/-- For a one-arm point its residual diagonal is 1 or 2, before subtracting
the number of neighboring leaves at which both arms are short. -/
def diagonal (short : Bool) (m : ℕ) : ZMod 3 :=
  1 + (if short then 1 else 0) - m

theorem internalUnit (m : ℕ) (h : m ≤ 3) : diagonal false m ≠ 0 ↔ m ≠ 1 := by
  interval_cases m <;> decide

theorem singleUnit (short : Bool) (m : ℕ) (h : m ≤ 2) :
    diagonal short m ≠ 0 ↔ m ≠ (if short then 2 else 1) := by
  cases short <;> interval_cases m <;> decide

/-- 4315 example: two pairs at the first point, then two (5,7),
one (6,8), and 8626 (5,6) pairs. -/
theorem exampleValue :
    3 + 8626 = 8629 ∧
    (contributes 5 (2,3) + contributes 5 (2,4) +
      2*contributes 5 (5,7) + contributes 5 (6,8) +
      8626*contributes 5 (5,6))%2=1 ∧
    diagonal false 2 ≠ 0 ∧ diagonal false 0 ≠ 0 := by decide

end Threshold
#print axioms Threshold.parity
#print axioms Threshold.exampleValue
