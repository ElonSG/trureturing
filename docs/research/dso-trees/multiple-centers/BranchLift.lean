import CoreThree

namespace CoreThree
open Polynomial

def factor (n : ℕ) (z a b : ℤ) (s : List ℕ) : ℤ :=
  a * (Lift.pair n z s).1 - b * (Lift.pair n z s).2

theorem longer (n : ℕ) (hn : n > 0) (z : ℤ) (s : List ℕ)
    (h : ∀ i ∈ s, n < i) :
    ((Lift.pair n z s).1 : ZMod 9) = (z : ZMod 9)^s.length ∧
    ((Lift.pair n z s).2 : ZMod 9) = 0 := by
  have hv : (Lift.v n z : ZMod 9) = 1 := by
    unfold Lift.v
    push_cast
    rw [show (9:ZMod 9) = 0 by decide,zero_pow hn.ne']
    simp
  induction s with
  | nil => simp [Lift.pair]
  | cons b s ih =>
    have hb := h b (by simp)
    obtain ⟨hw,hw'⟩ := ih (fun i hi => h i (by simp [hi]))
    have hf' : (Lift.f n z b : ZMod 9) = (z : ZMod 9) := by
      unfold Lift.f
      push_cast
      rw [hv,show (9:ZMod 9)=0 by decide,zero_pow (show b-n≠0 by omega),show n-b=0 by omega]
      simp
    have ht' : (Lift.tail n z b : ZMod 9) = 0 := by
      unfold Lift.tail
      push_cast
      rw [show (9:ZMod 9)=0 by decide,zero_pow (show 1+min n (b-1)-min n b≠0 by omega)]
      simp
    simp [Lift.pair,hf',ht',hw,hw',pow_succ,mul_comm]

theorem first_arm (n : ℕ) (hn : n > 0) (z : ℤ) (s : List ℕ)
    (h : ∀ i ∈ s, n < i) :
    ((Lift.pair n z (n::s)).1 : ZMod 9) = ((z : ZMod 9)+1)*(z:ZMod 9)^s.length ∧
    ((Lift.pair n z (n::s)).2 : ZMod 9) = (z : ZMod 9)^s.length := by
  have hv : (Lift.v n z : ZMod 9) = 1 := by
    unfold Lift.v
    push_cast
    rw [show (9:ZMod 9) = 0 by decide,zero_pow hn.ne']
    simp
  have hf : (Lift.f n z n : ZMod 9) = (z : ZMod 9)+1 := by
    unfold Lift.f
    push_cast
    rw [hv,show (9:ZMod 9)=0 by decide]
    simp
  have ht : (Lift.tail n z n : ZMod 9) = 1 := by
    unfold Lift.tail Lift.f
    push_cast
    rw [hv,show (9:ZMod 9)=0 by decide,
      show 1+min n (n-1)-min n n=0 by omega,
      show n-(n-1)=1 by omega,show n-1-n=0 by omega]
    simp
  have hs := longer n hn z s h
  simp [Lift.pair,hf,ht,hs.1,hs.2]

private theorem unit_power (z : ℤ) (hz : z = 1 ∨ z = 4) (k : ℕ) :
    (z:ZMod 9)^k = 1 ∨ (z:ZMod 9)^k = 4 ∨ (z:ZMod 9)^k = 7 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    rcases hz with rfl | rfl <;> rcases ih with h | h | h <;> rw [h] <;> decide

theorem unmarked (n : ℕ) (hn : n > 0) (z a b : ℤ) (hz : z = 1 ∨ z = 4)
    (ha : (a : ZMod 9) = 1) (s : List ℕ) (hs : ∀ i ∈ s, n < i) :
    factor n z a b s % 3 ≠ 0 := by
  have hl := longer n hn z s hs
  have he : (factor n z a b s : ZMod 9) = (z : ZMod 9)^s.length := by
    simp [factor,ha,hl.1,hl.2]
  rcases unit_power z hz s.length with h|h|h <;> rw [h] at he
  · have hr := (ZMod.intCast_eq_intCast_iff' (factor n z a b s) 1 9).mp he
    omega
  · have hr := (ZMod.intCast_eq_intCast_iff' (factor n z a b s) 4 9).mp he
    omega
  · have hr := (ZMod.intCast_eq_intCast_iff' (factor n z a b s) 7 9).mp he
    omega

theorem marked (n : ℕ) (hn : n > 0) (z a b : ℤ) (hz : z = 1 ∨ z = 4)
    (ha : (a : ZMod 9) = 1)
    (hb : (z:ZMod 9)+1-(b:ZMod 9) = 3 ∨ (z:ZMod 9)+1-(b:ZMod 9) = 6)
    (s : List ℕ) (hs : ∀ i ∈ s, n < i) :
    ∃ val : ℤ, factor n z a b (n::s) = 3*val ∧ val%3 ≠ 0 := by
  have hl := first_arm n hn z s hs
  have he : (factor n z a b (n::s) : ZMod 9) =
      ((z:ZMod 9)+1-(b:ZMod 9)) * (z:ZMod 9)^s.length := by
    simp only [factor,Int.cast_sub,Int.cast_mul,ha,hl.1,hl.2]
    ring
  have hr : (factor n z a b (n::s) : ZMod 9) = 3 ∨ (factor n z a b (n::s) : ZMod 9) = 6 := by
    rw [he]
    rcases hb with h|h <;> rcases unit_power z hz s.length with hu|hu|hu <;> rw [h,hu] <;> decide
  have hr' : factor n z a b (n::s) % 9 = 3 ∨ factor n z a b (n::s) % 9 = 6 := by
    rcases hr with h|h
    · exact Or.inl ((ZMod.intCast_eq_intCast_iff' _ 3 9).mp h)
    · exact Or.inr ((ZMod.intCast_eq_intCast_iff' _ 6 9).mp h)
  exact ⟨factor n z a b (n::s) / 3, by omega, by omega⟩

theorem coeff_choice (d : ℕ) (hd : d % 3 = 0) :
    ∃ z : ℤ, (z = 1 ∨ z = 4) ∧
      ∀ b : ZMod 9, b*((d:ZMod 9)+2)^2 = 2*((d:ZMod 9)^2+4) →
      (z:ZMod 9)+1-b = 3 ∨ (z:ZMod 9)+1-b = 6 := by
  have hc : ∀ x : ZMod 9, x.val % 3 = 0 → ∃ z : ℤ, (z = 1 ∨ z = 4) ∧
      ∀ b : ZMod 9, b*(x+2)^2 = 2*(x^2+4) →
      (z:ZMod 9)+1-b = 3 ∨ (z:ZMod 9)+1-b = 6 := by
    intro x hx
    have h : x = 0 ∨ x = 3 ∨ x = 6 := by
      have hval : x.val = 0 ∨ x.val = 3 ∨ x.val = 6 := by have := x.val_lt; omega
      rw [← ZMod.natCast_zmod_val x]
      rcases hval with h|h|h <;> simp [h]
    rcases h with rfl|rfl|rfl
    · exact ⟨4,Or.inr rfl,by decide⟩
    · exact ⟨1,Or.inl rfl,by decide⟩
    · exact ⟨1,Or.inl rfl,by decide⟩
  exact hc d (by rw [ZMod.val_natCast]; omega)

end CoreThree
