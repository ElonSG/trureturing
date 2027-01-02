import Mathlib

namespace NoLeafThirdLayer

open Matrix
open scoped Matrix

/-- The transfer matrix for the path after eliminating its pendant paths. -/
def step (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 2) R := !![65, -484; 1, 0]

/-- Actual path order is 2n+3 and its number of maximum matchings is n+2. -/
def loadPath (R : Type*) [Ring R] (n : ℕ) : R :=
  let v := (step R ^ (2*n)).mulVec ![4799, 85]
  85*v 0 - 726*v 1

theorem closedStep (R : Type*) [Ring R] :
    step R ^ 2 = !![3741, -31460; 65, -484] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [step, pow_two, Matrix.mul_apply, Fin.sum_univ_two]

theorem additive (R : Type*) [CommRing R] (d n : ℕ) (s : R)
    (h : step R ^ (2*d) = s • (1 : Matrix (Fin 2) (Fin 2) R)) :
    loadPath R (d+n) = s * loadPath R n := by
  unfold loadPath
  rw [Nat.mul_add, pow_add, h, smul_mul_assoc, Matrix.one_mul, Matrix.smul_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem reduced (R : Type*) [CommRing R] (d n : ℕ) (s : R)
    (h : step R ^ (2*d) = s • (1 : Matrix (Fin 2) (Fin 2) R)) (hs : IsUnit s) :
    loadPath R n = 0 ↔ loadPath R (n%d) = 0 := by
  conv_lhs =>
    rw [← Nat.mod_add_div n d]
  generalize n % d = i
  generalize n / d = j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, Nat.add_comm _ d, additive R d _ s h,
      hs.mul_right_eq_zero, ih]

theorem step3 : step (ZMod 3) ^ 6 = 1 := by
  decide +kernel

theorem step27 : step (ZMod 27) ^ 54 = 1 := by
  decide +kernel

theorem step29 : step (ZMod 29) ^ 6 = (25 : ZMod 29) • 1 := by
  decide +kernel

theorem step841 : step (ZMod 841) ^ 174 = (605 : ZMod 841) • 1 := by
  decide +kernel

theorem step625 : step (ZMod 625) ^ 250 = 1 := by
  decide +kernel

theorem step3125 : step (ZMod 3125) ^ 1250 = 1 := by
  decide +kernel

private theorem zero3Aux (i : Fin 3) : loadPath (ZMod 3) i = 0 ↔ i.val = 2 := by
  revert i
  decide +kernel

private theorem zero27Aux (i : Fin 27) : loadPath (ZMod 27) i = 0 ↔ i.val = 14 := by
  revert i
  decide +kernel

private theorem zero29Aux (i : Fin 3) : loadPath (ZMod 29) i = 0 ↔ i.val = 2 := by
  revert i
  decide +kernel

private theorem zero841Aux (i : Fin 87) : loadPath (ZMod 841) i = 0 ↔ i.val = 50 := by
  revert i
  decide +kernel

private theorem zero625Aux (i : Fin 125) : loadPath (ZMod 625) i = 0 ↔ i.val = 88 := by
  revert i
  decide +kernel

private theorem zero3125Aux (i : Fin 625) : loadPath (ZMod 3125) i = 0 ↔ i.val = 88 := by
  revert i
  decide +kernel

theorem zero3 (n : ℕ) : loadPath (ZMod 3) n = 0 ↔ n%3 = 2 := by
  rw [reduced _ 3 n 1 (by simpa using step3) isUnit_one]
  exact zero3Aux ⟨n%3, Nat.mod_lt _ (by decide)⟩

theorem zero27 (n : ℕ) : loadPath (ZMod 27) n = 0 ↔ n%27 = 14 := by
  rw [reduced _ 27 n 1 (by simpa using step27) isUnit_one]
  exact zero27Aux ⟨n%27, Nat.mod_lt _ (by decide)⟩

theorem zero29 (n : ℕ) : loadPath (ZMod 29) n = 0 ↔ n%3 = 2 := by
  rw [reduced _ 3 n 25 step29 (ZMod.isUnit_iff_coprime 25 29 |>.mpr (by decide))]
  exact zero29Aux ⟨n%3, Nat.mod_lt _ (by decide)⟩

theorem zero841 (n : ℕ) : loadPath (ZMod 841) n = 0 ↔ n%87 = 50 := by
  rw [reduced _ 87 n 605 step841 (ZMod.isUnit_iff_coprime 605 841 |>.mpr (by decide))]
  exact zero841Aux ⟨n%87, Nat.mod_lt _ (by decide)⟩

theorem zero625 (n : ℕ) : loadPath (ZMod 625) n = 0 ↔ n%125 = 88 := by
  rw [reduced _ 125 n 1 (by simpa using step625) isUnit_one]
  exact zero625Aux ⟨n%125, Nat.mod_lt _ (by decide)⟩

theorem zero3125 (n : ℕ) : loadPath (ZMod 3125) n = 0 ↔ n%625 = 88 := by
  rw [reduced _ 625 n 1 (by simpa using step3125) isUnit_one]
  exact zero3125Aux ⟨n%625, Nat.mod_lt _ (by decide)⟩

theorem chinese (N : ℕ) (h₁ : N%25=15) (h₂ : N%9=7) (h₃ : N%87=52) :
    N%6525=2140 := by omega

end NoLeafThirdLayer
#print axioms NoLeafThirdLayer.zero841
#print axioms NoLeafThirdLayer.zero3125
#print axioms NoLeafThirdLayer.chinese
