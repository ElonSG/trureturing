import Mathlib

namespace ArmResidues
def step (u r : ZMod 25) : ZMod 25 := u * (5*u-9*r)⁻¹
def first (u : ZMod 25) : ZMod 25 := u * (5*u-2)⁻¹
def third (u : ZMod 25) : ZMod 25 := step u (first u)

theorem step_twice (u r : ZMod 25) (hu : u.val % 5 = 1)
    (hr : r.val % 5 = 2 ∨ r.val % 5 = 3) :
    step u (step u r) = r + 10 ∧ (step u r).val % 5 ≠ 0 := by
  revert u r
  decide +kernel

theorem start (z : ZMod 25) :
    first (1+5*z) + third (1+5*z) = 5 * (1-13*z) ∧
      (first (1+5*z)).val % 5 = 2 ∧ (third (1+5*z)).val % 5 = 3 := by
  revert z
  decide +kernel

def evenRatio (u : ZMod 25) : ℕ → ZMod 25
  | 0 => first u
  | j+1 => step u (step u (evenRatio u j))

def oddRatio (u : ZMod 25) : ℕ → ZMod 25
  | 0 => third u
  | j+1 => step u (step u (oddRatio u j))

theorem mixed (z : ZMod 25) (h j : ℕ) :
    evenRatio (1+5*z) h + oddRatio (1+5*z) j =
    5*(2*(h:ZMod 25)+2*(j:ZMod 25)+1-13*z) := by
  let u := 1 + 5*z
  have hu : u.val%5 = 1 := by
    have h0 : ∀ v : ZMod 25, (1+5*v).val%5=1 := by decide +kernel
    exact h0 z
  have hmove : ∀ r : ZMod 25, r.val%5=2 ∨ r.val%5=3 →
      (r+10).val%5=2 ∨ (r+10).val%5=3 := by decide +kernel
  have h₁ : ∀ i, evenRatio u i = first u + 10*i ∧
      ((evenRatio u i).val%5=2 ∨ (evenRatio u i).val%5=3) := by
    intro i
    induction i with
    | zero => exact ⟨by simp [evenRatio], Or.inl (start z).2.1⟩
    | succ i ih =>
      rw [evenRatio,(step_twice u _ hu ih.2).1]
      exact ⟨by rw [ih.1,Nat.cast_succ];ring, hmove _ ih.2⟩
  have h₂ : ∀ i, oddRatio u i = third u + 10*i ∧
      ((oddRatio u i).val%5=2 ∨ (oddRatio u i).val%5=3) := by
    intro i
    induction i with
    | zero => exact ⟨by simp [oddRatio], Or.inr (start z).2.2⟩
    | succ i ih =>
      rw [oddRatio,(step_twice u _ hu ih.2).1]
      exact ⟨by rw [ih.1,Nat.cast_succ];ring, hmove _ ih.2⟩
  change evenRatio u h + oddRatio u j = _
  rw [(h₁ h).1,(h₂ j).1]
  linear_combination (start z).1

def arm (i : ℕ) : ℚ :=
  match i%6 with
  | 0 => 10/9
  | 1 => 1
  | 2 => -1/9
  | 3 => -10/9
  | 4 => -1
  | _ => 1/9

theorem nine_recurrence (j : ℕ) :
    arm (j+2) = arm (j+1) - arm j ∧
    arm (j+1) / arm (j+2) =
      (if (j+2)%3=0 then 1/10 else if (j+2)%3=1 then 10/9 else -9) := by
  have hh : (j+2)%6 = (j%6+2)%6 := by omega
  have hh' : (j+1)%6 = (j%6+1)%6 := by omega
  have h₃ : (j+2)%3 = (j%6+2)%3 := by omega
  unfold arm
  rw [hh,hh',h₃]
  have h : j%6 < 6 := Nat.mod_lt _ (by decide)
  interval_cases j%6 <;> norm_num

end ArmResidues
#print axioms ArmResidues.mixed
#print axioms ArmResidues.nine_recurrence
