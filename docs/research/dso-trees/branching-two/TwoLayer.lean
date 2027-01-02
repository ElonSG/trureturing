import NormUnit
import FiveLayer

namespace BranchingTwo

open Polynomial

/-- Diagonal after division by eight at an internal center. -/
def coreDiagonal (b : ℕ) : ℤ := 250 - 26*(b:ℤ)

/-- Diagonal after division by eight at an internal center only. -/
def diagonal (leaf : Bool) (b : ℕ) : ℤ :=
  if leaf then 1567 else coreDiagonal b

/-- The edge factor divided by the product of its two center scales. -/
def edge (numberOfLeaves : ℕ) : ℤ := -5625 * 8^numberOfLeaves

theorem center_identity (leaf : Bool) (b : ℕ) (h : leaf = true → b = 1) :
    FiveLayer.diag b (if leaf then 1 else 0) =
      (if leaf then 1 else 8) * diagonal leaf b := by
  cases leaf with
  | false => simp [FiveLayer.diag, diagonal, coreDiagonal]; ring
  | true => norm_num [h rfl, FiveLayer.diag, diagonal]

theorem edge_identity (numberOfLeaves numberOfInternal : ℕ)
    (h : numberOfLeaves + numberOfInternal = 2) :
    -360000 = 8^numberOfInternal * edge numberOfLeaves := by
  unfold edge
  calc
    (-360000 : ℤ) = -5625 * 8^2 := by norm_num
    _ = 8^numberOfInternal * (-5625 * 8^numberOfLeaves) := by
      rw [mul_left_comm, ←pow_add, Nat.add_comm numberOfInternal, h]

theorem local_residues :
    (diagonal true 1 : ZMod 8) = 7 ∧
    (diagonal false 0 : ZMod 8) = 2 ∧
    (diagonal false 1 : ZMod 8) = 0 ∧
    (edge 0 : ZMod 8) = 7 ∧
    (edge 1 : ZMod 8) = 0 ∧
    (edge 2 : ZMod 8) = 0 := by decide

theorem core_term_mod (m r z : ℕ) :
    ((-5625:ℤ)^m * 250^r * 224^z : ZMod 8) =
      (-1)^m * 2^r * (0:ZMod 8)^z := by
  push_cast
  rw [show (-5625:ZMod 8) = -1 by decide, show (250:ZMod 8) = 2 by decide, show (224:ZMod 8) = 0 by decide]

/-- The binary unit test for the compressed integer, after the center
    row scaling and the arm factors have been separated. -/
theorem no_value (l k q : ℕ) (hk : Even (l+k)) (hq : Odd q) (c : ℤ)
    (hc : c % 8 = 1 ∨ c % 8 = 7) (x y : ℚ)
    (he : x^2 - 2*y^2 =
      ((c:ℚ) / (2^(4*l+k)*125^(l+k))) * (9/10)^q) : False := by
  let D : ℚ := 2^(4*l+k) * 125^(l+k) * 10^q
  have hD : D ≠ 0 := by unfold D; positivity
  have hu : (c * (125:ℤ)^(l+k) * 45^q)%8 = 3 ∨
      (c * (125:ℤ)^(l+k) * 45^q)%8 = 5 := by
    have hmod (i : ℕ) : (5:ZMod 8)^i = if Even i then 1 else 5 := by
      induction i with
      | zero => decide
      | succ i ih =>
        rw [pow_succ,ih]
        by_cases e : Even i
        · rw [ite_eq_left e, ite_eq_right (by simp [Nat.even_add_one,e])]
          decide
        · rw [ite_eq_right e, ite_eq_left (by simp [Nat.even_add_one,e])]
          decide
    have ho : ¬ Even q := Nat.not_even_iff_odd.mpr hq
    have hcast : (c:ZMod 8) = 1 ∨ (c:ZMod 8) = 7 := by
      rcases hc with hc|hc
      · exact Or.inl ((ZMod.intCast_eq_intCast_iff' _ 1 8).mpr hc)
      · exact Or.inr ((ZMod.intCast_eq_intCast_iff' _ 7 8).mpr hc)
    have hunit : ((c * (125:ℤ)^(l+k) * 45^q : ℤ) : ZMod 8) = 3 ∨
        ((c * (125:ℤ)^(l+k) * 45^q : ℤ) : ZMod 8) = 5 := by
      push_cast
      rw [show (125:ZMod 8)=5 by decide,show (45:ZMod 8)=5 by decide,
        hmod (l+k),hmod q,ite_eq_left hk,ite_eq_right ho,mul_one]
      rcases hcast with h|h <;> rw [h] <;> decide
    exact hunit.imp (fun h => (ZMod.intCast_eq_intCast_iff' _ 3 8).mp h)
      (fun h => (ZMod.intCast_eq_intCast_iff' _ 5 8).mp h)
  apply Hundred.no_norm (4*l+k+q) _ hu (D*x) (D*y)
  push_cast
  rw [show (D*x)^2-2*(D*y)^2 = D^2*(x^2-2*y^2) by ring, he]
  unfold D
  rw [div_pow,pow_add,show (10:ℚ)=2*5 by norm_num,mul_pow,
    show (45:ℚ)^q=9^q*5^q by rw [←mul_pow]; norm_num]
  field_simp
  rw [mul_pow,pow_add]
  ring

end BranchingTwo
