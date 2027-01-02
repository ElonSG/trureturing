import ArmParity

namespace Hundred
open Polynomial

def arm : ℕ → ℤ
  | 0 => 1
  | 1 => 10
  | 2 => 90
  | n+3 => 10 * arm (n+2) - 9*arm (n+1)

theorem arm_value (n : ℕ) : arm (n+1) = 10*9^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [arm]
    | 1 => simp [arm]
    | n+2 =>
      rw [arm,ih (n+1) (by omega),ih n (by omega),pow_succ,pow_succ]
      ring

def core : ℕ → ℤ
  | 0 => 1
  | 1 => 224
  | n+2 => 224*core (n+1) - 5625*core n

def total (k : ℕ) : ℤ :=
  1567^2 * core (2*k) - 2*1567*(8*5625)*core (2*k-1) +
    (8*5625)^2*core (2*k-2)

theorem core_mod (k : ℕ) :
    (core (2*k) : ZMod 8) = (-1)^k ∧ (core (2*k+1) : ZMod 8) = 0 := by
  induction k with
  | zero => simp only [core,pow_zero]; decide
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+2 by omega]
    have he : (core (2*k+2) : ZMod 8) = (-1)^(k+1) := by
      rw [core]
      push_cast
      rw [ih.1,ih.2,pow_succ,show (5625:ZMod 8)=1 by decide]
      ring
    refine ⟨he,?_⟩
    rw [show 2*k+2+1=(2*k+1)+2 by omega,core]
    push_cast
    rw [show 2*k+1+1=2*k+2 by omega,he,ih.2,show (224:ZMod 8)=0 by decide]
    ring

theorem total_mod (k : ℕ) : (total k : ZMod 8) = (-1)^k := by
  unfold total
  push_cast
  rw [(core_mod k).1,show (2455489:ZMod 8)=1 by decide,show (141030000:ZMod 8)=0 by decide,show (2025000000:ZMod 8)=0 by decide]
  ring

theorem obstruction (k q : ℕ) (hq : Odd q) :
    (total k * (125:ℤ)^(2*k+2)*9^q*5^q) % 8 = 3 ∨
      (total k * (125:ℤ)^(2*k+2)*9^q*5^q) % 8 = 5 := by
  have he : ((total k * (125:ℤ)^(2*k+2)*9^q*5^q : ℤ) : ZMod 8) = (-1)^k*5 := by
    push_cast
    rw [total_mod,show (9:ZMod 8)=1 by decide,one_pow,mul_one,
      show 2*k+2=2*(k+1) by omega,pow_mul,show (125:ZMod 8)^2 = 1 by decide,one_pow,mul_one]
    obtain ⟨q,hq⟩ := hq
    rw [hq,pow_succ,pow_mul,show (5:ZMod 8)^2=1 by decide,one_pow,one_mul]
  rcases Nat.even_or_odd k with hk | hk
  · rw [hk.neg_one_pow,one_mul] at he
    exact Or.inr ((ZMod.intCast_eq_intCast_iff' _ 5 8).mp he)
  · rw [hk.neg_one_pow,show (-1:ZMod 8)*5=3 by decide] at he
    exact Or.inl ((ZMod.intCast_eq_intCast_iff' _ 3 8).mp he)

end Hundred
