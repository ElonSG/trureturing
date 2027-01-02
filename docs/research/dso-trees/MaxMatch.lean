import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace WeightedPath

/-- Total weight of the largest matchings of the path on k vertices
starting at vertex i. Each selected edge contributes its given weight.
An odd-size suffix can leave its first vertex uncovered. -/
def tower (w : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | k+2 =>
      if k % 2 = 0 then w i * tower w (i+2) k
      else tower w (i+1) (k+1) + w i * tower w (i+2) k

theorem tower_even_step (w : ℕ → ℕ) (i k : ℕ) :
    tower w i (2*k+2) = w i * tower w (i+2) (2*k) := by
  rw [tower,ite_eq_left (by omega)]

theorem tower_odd_step (w : ℕ → ℕ) (i k : ℕ) :
    tower w i (2*k+3) = tower w (i+1) (2*k+2) + w i * tower w (i+2) (2*k+1) := by
  rw [tower,ite_eq_right (by omega)]

theorem tail_even (w : ℕ → ℕ) (k i : ℕ)
    (hend : w (i+2*k) = 10)
    (hint : ∀ j, i ≤ j → j < i+2*k → w j = 9) :
    tower w i (2*k+2) = 10*9^k := by
  induction k generalizing i with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero] at hend
    simp [tower,hend]
  | succ k ih =>
    rw [tower_even_step,hint i le_rfl (by omega),show 2*(k+1) = 2*k+2 by omega,
      ih (i+2) (by convert hend using 2; omega) (fun j hj hk => hint j (by omega) (by omega))]
    ring

theorem tail_odd (w : ℕ → ℕ) (k i : ℕ)
    (hend : w (i+2*k+1) = 10)
    (hint : ∀ j, i ≤ j → j < i+2*k+1 → w j = 9) :
    tower w i (2*k+3) = (10*k+19)*9^k := by
  induction k generalizing i with
  | zero =>
    have he : w (i+1) = 10 := by simpa using hend
    have hi := hint i le_rfl (by omega)
    simp [tower,hi,he]
  | succ k ih =>
    rw [tower_odd_step,tail_even w (k+1) (i+1) (by convert hend using 2; omega)
      (fun j hj hk => hint j (by omega) (by omega)),hint i le_rfl (by omega),
      show 2*(k+1)+1 = 2*k+3 by omega,
      ih (i+2) (by convert hend using 2; omega) (fun j hj hk => hint j (by omega) (by omega))]
    ring

theorem odd_tower (m : ℕ) (hm : 2 ≤ m) (w : ℕ → ℕ)
    (hw : ∀ i < 2*m, w i = if i = 0 ∨ i+1=2*m then 10 else 9) :
    tower w 0 (2*m+1) = 20*9^(m-2)*(5*m+4) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hm
  subst m
  have hu : w 0 = 10 := by rw [hw _ (by omega)]; simp
  have he : w (2*k+3) = 10 := by rw [hw _ (by omega),ite_eq_left (by omega)]
  have hi (j : ℕ) (hj : 1 ≤ j) (hj' : j < 2*k+3) : w j = 9 := by
    rw [hw _ (by omega),ite_eq_right (by omega)]
  rw [show 2*(2+k)+1 = 2*(k+1)+3 by omega,tower_odd_step,hu,
    tail_even w (k+1) 1 (by convert he using 2; omega) (fun j hj hh => hi j hj (by omega)),
    show 2*(k+1)+1 = 2*k+3 by omega,
    tail_odd w k 2 (by convert he using 2; omega) (fun j hj hh => hi j (by omega) (by omega)),
    show 2+k-2 = k by omega]
  ring

#print axioms odd_tower
end WeightedPath
