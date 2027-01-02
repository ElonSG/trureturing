import Xor5
namespace Task5
open Matrix
private def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total f n + f n
private theorem as_sum (f : ℕ → ℕ) (n : ℕ) :
    total f n = ∑ k : Fin n, f k.val := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, Finset.sum_range_succ]

private def cnt (i : ℕ) : ℕ :=
  total (fun k => if label i (k+1) = 0 then 1 else 0) 24

private def conv (x : ℕ) : ℕ := total (fun y => cnt y * cnt (x ^^^ y)) 128

private def verify : ℕ → Bool
  | 0 => true
  | x+1 => verify x && (conv x == 32*cnt x + 4416)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private theorem verified : verify 128 = true := by decide +kernel

private theorem conv_ok (x : ℕ) (hx : x < 128) : conv x = 32 * cnt x + 4416 := by
  suffices hh : ∀ n, verify n = true → x < n → conv x = 32*cnt x+4416 from hh 128 verified hx
  intro n
  induction n with
  | zero => intro _ h; exact (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    rw [verify,Bool.and_eq_true,beq_iff_eq]
    intro hv h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with he|he
    · rw [he]; exact hv.2
    · exact ih hv.1 he

private theorem value (p q : Pts) : D p q = (cnt (p.val ^^^ q.val) : ℝ) := by
  unfold cnt D
  rw [as_sum, Nat.cast_sum, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [partition,same]
  split <;> simp

private def translate (p : Pts) : Pts ≃ Pts :=
  let f : Pts → Pts := fun q => ⟨p.val ^^^ q.val,
    Nat.xor_lt_two_pow (n:=7) p.isLt q.isLt⟩
  have hi : Function.Involutive f := by
    intro q
    ext
    simp [f, ← Nat.xor_assoc]
  ⟨f,f,hi,hi⟩

theorem dd : D * D = (32:ℝ) • D + (4416:ℝ) • J := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,J,
    mul_one,value]
  rw [← Equiv.sum_comp (translate i) (fun k => (cnt (i.val ^^^ k.val):ℝ) * cnt (k.val ^^^ j.val))]
  have h := conv_ok (i.val ^^^ j.val) (Nat.xor_lt_two_pow (n:=7) i.isLt j.isLt)
  unfold conv at h
  rw [as_sum] at h
  have hh := congrArg (fun z : ℕ => (z:ℝ)) h
  simp only [Nat.cast_sum,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh
  rw [← hh]
  apply Finset.sum_congr rfl
  intro k _
  change (cnt (i.val ^^^ (i.val ^^^ k.val)):ℝ) * cnt ((i.val ^^^ k.val) ^^^ j.val) = _
  rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,Nat.xor_assoc,Nat.xor_comm k.val j.val,Nat.xor_assoc]

private theorem row : total cnt 128 = 768 := by decide +kernel

theorem dj : D * J = (768:ℝ) • J := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply,smul_eq_mul,J,mul_one,value]
  rw [← Equiv.sum_comp (translate i) (fun k => (cnt (i.val ^^^ k.val):ℝ))]
  have h := congrArg (fun z : ℕ => (z:ℝ)) row
  rw [as_sum,Nat.cast_sum,Nat.cast_ofNat] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro k _
  change (cnt (i.val ^^^ (i.val ^^^ k.val)):ℝ) = _
  rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

#print axioms dd
#print axioms dj
end Task5
