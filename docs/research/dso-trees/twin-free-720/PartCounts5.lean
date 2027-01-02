import Cert5

namespace Task5
open Matrix Finset
private def count (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => count f n + (f n).toNat

private theorem count_card (f : ℕ → Bool) (n : ℕ) :
    count f n = ((Finset.range n).filter (fun i => f i = true)).card := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [count,ih,Finset.range_add_one]
    by_cases h : f n = true <;> simp [Finset.filter_insert,h]

private def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => every f n && f n

private theorem of_every {f : ℕ → Bool} {n : ℕ} (h : every f n = true) (i : ℕ) (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every,Bool.and_eq_true] at h
    by_cases e : i = n
    · exact e.symm ▸ h.2
    exact ih h.1 (by omega)

set_option maxHeartbeats 4000000 in
private theorem common : every (fun d => every (fun a => every (fun b =>
    count (fun p => ((label p (d+1) == a) && (p%8 == b))) 128 == 4) 8) 4) 24 = true := by
  decide +kernel

private theorem single : every (fun a => count (fun p => p%8 == a) 128 == 16) 8 = true := by
  decide +kernel

private theorem total (f : ℕ → Bool) (n : ℕ) (h : count f 128 = n) :
    ∑ x : Pts, (if f x.val then (1:ℝ) else 0) = n := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if f i then (1:ℝ) else 0) 128,
    sum_boole,← count_card,h]

theorem uj : U * J = (16 : ℝ) • J := by
  ext i j
  have hp := beq_iff_eq.mp (of_every single (i.val%8) (by omega))
  have h := total _ _ hp
  simp only [Matrix.mul_apply,U,J,partition,Matrix.smul_apply,smul_eq_mul,mul_one]
  refine Eq.trans ?_ (show _ = (16:ℝ) from by simpa only [Nat.cast_ofNat] using h)
  apply sum_congr rfl
  intro x hx
  change (if i.val%8 = x.val%8 then (1:ℝ) else 0) = _
  simp only [beq_iff_eq]
  split_ifs <;> grind

theorem uu : U * U = (16 : ℝ) • U := by
  ext i j
  by_cases he : label i 0 = label j 0
  · have h := congrFun (congrFun uj i) j
    simp only [Matrix.mul_apply,U,J,partition,he,Matrix.smul_apply,smul_eq_mul,mul_one] at h
    simp only [Matrix.mul_apply,U,partition,he,Matrix.smul_apply,smul_eq_mul,
      ite_true,mul_one]
    refine Eq.trans ?_ h
    apply sum_congr rfl
    intro x hx
    by_cases hk : label j 0 = label x 0 <;> simp [hk,eq_comm]
  · simp only [Matrix.mul_apply,U,partition,he,Matrix.smul_apply,smul_eq_mul,ite_false,mul_zero]
    apply sum_eq_zero
    intro x hx
    by_cases hk : label i 0 = label x 0
    · simp [show label x 0 ≠ label j 0 from hk ▸ he]
    simp [hk]

private theorem du_part (d : Fin 24) (i j : Pts) :
    (partition (d.val+1)*U) i j = 4 := by
  have hp : label i (d.val+1) < 4 := by
    rw [label,ite_eq_right (by omega),ite_eq_left (by omega)]
    have ht (d : ℕ) : dot i d < 2 :=
      Nat.lt_of_le_of_lt Nat.and_le_right (by decide : 1 < 2)
    have h1 := ht (generators (d.val+1)).1
    have h2 := ht (generators (d.val+1)).2
    dsimp
    omega
  have hc := of_every (of_every (of_every common d.val d.isLt) _ hp) (j.val%8) (by omega)
  have h := total _ _ (beq_iff_eq.mp hc)
  simp only [Matrix.mul_apply,U,partition]
  refine Eq.trans ?_ (show _ = (4:ℝ) from by simpa only [Nat.cast_ofNat] using h)
  apply sum_congr rfl
  intro x hx
  change (if label i (d.val+1) = label x (d.val+1) then (1:ℝ) else 0) *
      (if x.val%8 = j.val%8 then 1 else 0) = _
  simp only [Bool.and_eq_true,beq_iff_eq]
  rw [ite_and]
  split_ifs <;> norm_num <;> grind

theorem du : D * U = (96 : ℝ) • J := by
  ext i j
  rw [D,Matrix.sum_mul,Matrix.sum_apply]
  simp [du_part,J]
  norm_num

end Task5
