import Cert5
import Task5Graph

namespace Task5
open Matrix

noncomputable def B : Matrix Pts Col ℝ := fun p b =>
  if inBlock p.val (128+b.val) then
    if b.val < 8 then Real.sqrt 5 else if b.val < 104 then 3 * Real.sqrt 2 / 2 else Real.sqrt 5
  else 0
open Finset
private theorem split_sum (f : ℕ → ℝ) (n l : ℕ) :
    ∑ i ∈ range (n*l), f i = ∑ j ∈ range n, ∑ k ∈ range l, f (j*l+k) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

private theorem block (p q : Pts) (d m : ℕ) (a : ℝ)
    (hp : label p d < m)
    (he : ∀ k, k < m → direction (first d+k) = d) :
    ∑ k ∈ range m, (if inBlock p.val (first d+k) then a else 0) *
        (if inBlock q.val (first d+k) then a else 0) =
      a^2 * partition d p q := by
  calc
    _ = ∑ k ∈ range m, if label p d = k then
        (if label p d = label q d then a^2 else 0) else 0 := by
      apply sum_congr rfl
      intro k hk
      simp only [inBlock,he k (mem_range.mp hk),beq_iff_eq,add_right_inj]
      by_cases e : label p d = k
      · subst k
        simp [sq,eq_comm]
      · simp [e]
    _ = _ := by
      rw [sum_ite_eq_of_mem _ _ (fun _ => if label p d = label q d then a^2 else 0) (mem_range.mpr hp)]
      simp [partition]

private theorem dot_lt (p d : ℕ) : dot p d < 2 :=
  Nat.lt_of_le_of_lt Nat.and_le_right (by decide : 1 < 2)

private theorem middle (p q : Pts) :
    ∑ j ∈ range (24*4), (if inBlock p.val (128+(8+j)) then 3 * Real.sqrt 2 / 2 else 0) *
      (if inBlock q.val (128+(8+j)) then 3 * Real.sqrt 2 / 2 else 0) = (9/2)*D p q := by
  rw [split_sum,D,Matrix.sum_apply,← Fin.sum_univ_eq_sum_range (fun j => _) 24]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hp : label p (j.val+1) < 4 := by
    rw [label,ite_eq_right (by omega),ite_eq_left (by omega)]
    have h1 := dot_lt p.val (generators (j.val+1)).1
    have h2 := dot_lt p.val (generators (j.val+1)).2
    dsimp
    omega
  have he (k : ℕ) (hk : k<4) : direction (first (j.val+1)+k) = j.val+1 := by
    unfold first direction
    split_ifs <;> omega
  have heq (k : ℕ) : 128 + (8 + (j.val*4 + k)) = first (j.val+1)+k := by
    have h : (j.val + 1) - 1 = j.val := by omega
    rw [first,ite_eq_right (by omega),ite_eq_left (by omega),h]
    omega
  simp_rw [heq]
  rw [block p q (j.val+1) 4 _ hp he,div_pow,mul_pow,Real.sq_sqrt (by norm_num)]
  norm_num


private theorem agreement (p q : Pts) :
    ∑ j ∈ range 7, partition (j+25) p q = 3+4*U p q := by
  have hdot (x : ℕ) (d : ℕ) (hd : d < 8) : dot x d = dot (x%8) d := by
    have he : x &&& d = (x%8) &&& d := by
      have h := Nat.and_mod_two_pow (a:=x) (b:=d) (n:=3)
      rw [Nat.mod_eq_of_lt (Nat.and_lt_two_pow _ (by exact hd : d < 2^3)),
        Nat.mod_eq_of_lt (by exact hd : d < 2^3)] at h
      exact h
    simp only [dot,he]
  have h (a b : Fin 8) :
      (if dot a 1 = dot b 1 then 1 else 0 : ℕ) +
      (if dot a 2 = dot b 2 then 1 else 0) +
      (if dot a 3 = dot b 3 then 1 else 0) +
      (if dot a 4 = dot b 4 then 1 else 0) +
      (if dot a 5 = dot b 5 then 1 else 0) +
      (if dot a 6 = dot b 6 then 1 else 0) +
      (if dot a 7 = dot b 7 then 1 else 0) = 3+4*(if a.val=b.val then 1 else 0) := by
    revert a b
    decide +kernel
  have hx := h ⟨p.val%8,by omega⟩ ⟨q.val%8,by omega⟩
  dsimp only at hx
  have he (i : ℕ) (hi : i < 7) : partition (i+25) p q =
      if dot (p.val%8) (i+1) = dot (q.val%8) (i+1) then 1 else 0 := by
    have hl (x : ℕ) : label x (i+25) = dot (x%8) (i+1) := by
      rw [label,ite_eq_right (by omega),ite_eq_right (by omega),show i+25-24=i+1 by omega,
        hdot x (i+1) (by omega)]
    simp only [partition,hl]
  rw [sum_congr rfl (fun i hi => he i (mem_range.mp hi))]
  simp only [sum_range_succ _ 6,sum_range_succ _ 5,sum_range_succ _ 4,sum_range_succ _ 3,sum_range_succ _ 2,sum_range_succ _ 1,sum_range_succ _ 0,sum_range_zero,zero_add,U,partition,
    show label p 0 = p.val%8 from rfl,show label q 0 = q.val%8 from rfl]
  exact_mod_cast hx

private theorem last_part (p q : Pts) :
    ∑ j ∈ range (7*2), (if inBlock p.val (128+(8+(24*4+j))) then Real.sqrt 5 else 0) *
      (if inBlock q.val (128+(8+(24*4+j))) then Real.sqrt 5 else 0) = 15 + 20*U p q := by
  rw [split_sum,show 15 + 20*U p q = 5*(3+4*U p q) by ring,← agreement,Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  have hp : label p (j+25) < 2 := by
    rw [label,ite_eq_right (by omega),ite_eq_right (by omega)]
    exact dot_lt _ _
  have he (k : ℕ) (hk : k<2) : direction (first (j+25)+k) = j+25 := by
    unfold first direction
    split_ifs <;> omega
  have heq (k : ℕ) : 128+(8+(24*4+(j*2+k))) = first (j+25)+k := by
    rw [first,ite_eq_right (by omega),ite_eq_right (by omega),show j+25-25=j by omega]
    omega
  simp_rw [heq]
  rw [block p q (j+25) 2 _ hp he,Real.sq_sqrt (by norm_num)]

theorem gram : B * Bᵀ = mix 15 25 (9/2) := by
  ext p q
  let f := fun i : ℕ =>
    if i < 8 then Real.sqrt 5 else if i < 104 then 3 * Real.sqrt 2 / 2 else Real.sqrt 5
  let g := fun i : ℕ => (if inBlock p.val (128+i) then f i else 0) *
      (if inBlock q.val (128+i) then f i else 0)
  rw [Matrix.mul_apply]
  change ∑ b : Fin 118, g b.val = _
  rw [Fin.sum_univ_eq_sum_range g 118,show 118 = 8+(24*4+7*2) by decide,
    sum_range_add,sum_range_add (fun i => g (8+i)) (24*4)]
  have h1 : ∑ i ∈ range 8, g i = 5 * U p q := by
    have h := block p q 0 8 (Real.sqrt 5) (by simp [label,Nat.mod_lt]) (by
      intro k hk; unfold direction first; split_ifs <;> omega)
    rw [Real.sq_sqrt (by norm_num)] at h
    refine Eq.trans ?_ h
    apply sum_congr rfl
    intro i hi
    simp [g,f,mem_range.mp hi,first]
  have h2 : ∑ i ∈ range (24*4), g (8+i) = (9/2)*D p q := by
    refine Eq.trans ?_ (middle p q)
    apply sum_congr rfl
    intro i hi
    have h := mem_range.mp hi
    simp [g,f,show ¬ 8+i<8 by omega,show 8+i<104 by omega]
  have h3 : ∑ i ∈ range (7*2), g (8+(24*4+i)) = 15 + 20*U p q := by
    refine Eq.trans ?_ (last_part p q)
    apply sum_congr rfl
    intro i hi
    simp [g,f,show ¬ 8+(24*4+i)<8 by omega,show ¬8+(24*4+i)<104 by omega]
  rw [h1,h2,h3]
  simp only [mix,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,J]
  ring

#print axioms gram
end Task5
