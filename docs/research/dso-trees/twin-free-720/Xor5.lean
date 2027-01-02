import Cert5
namespace Task5
open Matrix
private theorem xr (a b k : ℕ) : (a ^^^ b) >>> k = (a >>> k) ^^^ (b >>> k) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [Nat.testBit_shiftRight,Nat.testBit_xor]

private theorem dot_xor (a b d : ℕ) : dot (a ^^^ b) d = dot a d ^^^ dot b d := by
  unfold dot
  rw [Nat.and_comm (a ^^^ b) d, Nat.and_xor_distrib_left, Nat.and_comm d a, Nat.and_comm d b]
  simp only [xr]
  have aux (x y : ℕ) : (x ^^^ y) &&& 1 = x &&& 1 ^^^ y &&& 1 := by
    rw [Nat.and_comm _ 1, Nat.and_xor_distrib_left, Nat.and_comm 1 x, Nat.and_comm 1 y]
  simp only [aux]
  ac_rfl

private theorem xor_zero (i j : ℕ) : i ^^^ j = 0 ↔ i = j := by
  refine ⟨fun h => ?_, fun h => h ▸ Nat.xor_self _⟩
  have h' := congrArg (fun x => x ^^^ j) h
  simpa [Nat.xor_assoc] using h'

theorem same (i j k : ℕ) :
    label i (k+1) = label j (k+1) ↔ label (i ^^^ j) (k+1) = 0 := by
  simp only [label, Nat.add_one_ne_zero, ite_false, dot_xor]
  have hb (a b : ℕ) : dot a b ≤ 1 := Nat.and_le_right
  split
  · rw [Nat.add_eq_zero_iff, Nat.mul_eq_zero, xor_zero,xor_zero]
    generalize generators (k+1) = v
    have := hb i v.1
    have := hb j v.1
    omega
  · exact (xor_zero _ _).symm
end Task5
