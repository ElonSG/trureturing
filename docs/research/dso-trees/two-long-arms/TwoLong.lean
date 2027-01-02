import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic

namespace TwoLong

/-- In the critical branch d = 6 mod 8 with 9 dividing d - 2,
the direct-leaf denominator has a suitable prime divisor. -/
theorem direct_prime (d : ℕ) (hd : d%8=6) (h3 : d%9=2) :
    ∃ p : ℕ, p.Prime ∧ 3<p ∧ p ∣ d+1 ∧ jacobiSym (-6) p = -1 := by
  let v := (d+1)/3
  have hv : d+1=3*v := by dsimp [v]; omega
  have h8 : v%8=5 := by omega
  have h1 : v%3=1 := by omega
  have hodd : Odd v := Nat.odd_iff.mpr (by omega)
  have hJ : jacobiSym (-6) v = -1 := by
    rw [show (-6:ℤ) = (-1)*2*3 by norm_num,jacobiSym.mul_left,jacobiSym.mul_left,
      jacobiSym.at_neg_one hodd,jacobiSym.at_two hodd,ZMod.χ₄_nat_eq_if_mod_four,
      ZMod.χ₈_nat_eq_if_mod_eight,show v%2=1 by omega,show v%4=1 by omega,h8,
      show (3:ℤ)=↑(3:ℕ) by norm_num,
      jacobiSym.quadratic_reciprocity_one_mod_four' (by decide : Odd 3) (by omega : v%4=1),
      jacobiSym.mod_left,show (v:ℤ) % ↑(3:ℕ)=1 by omega,jacobiSym.one_left]
    norm_num
  obtain ⟨p,hp,hpv,hjp⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hJ
  have hp3 : 3<p := by
    by_contra hh
    obtain ⟨a,ha⟩ := hpv
    have hp2 : 2 ≤ p := hp.two_le
    rcases (show p=2 ∨ p=3 by omega) with h|h <;> rw [h] at ha <;> omega
  exact ⟨p,hp,hp3,hv ▸ dvd_mul_of_dvd_right hpv 3,hjp⟩

/-- Period-six evaluation at Y = 5I. -/
def path : ℕ → ZMod 8
  | 0 => 1
  | 1 => 1
  | 2 => 7
  | n+3 => path (n+2) - 5*path (n+1)

private theorem period (n : ℕ) : path (n+6+1) = path (n+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => decide +kernel
    | 1 => decide +kernel
    | k+2 =>
      rw [show k+2+6+1=(k+1+6)+2 by omega]
      change path ((k+1+6)+1) - 5*path (k+6+1) = path (k+2)-5*path (k+1)
      rw [ih (k+1) (by omega),ih k (by omega)]

private theorem block (w j : ℕ) (hj : 0<j) : path (6*w+j)=path j := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [show 6*(w+1)+j=(6*w+j-1)+6+1 by omega,period,
      show 6*w+j-1+1=6*w+j by omega,ih]

theorem unit_value (w : ℕ) (hw : 0<w) :
    -5*(path (6*w)*path (6*w+2)+path (6*w+1)^2) = (5:ZMod 8) := by
  rw [show 6*w = 6*(w-1)+6 by omega,block (w-1) 6 (by decide)]
  rw [show 6*(w-1)+6 = 6*w by omega,block w 2 (by decide),block w 1 (by decide)]
  decide +kernel

theorem unit_obstruction (a b : ℤ) (ha : a%2=1) :
    (a^2-10*b^2)%8 ≠ 5 := by
  have h : (a:ZMod 8)^2 = 1 := by
    have hz : (a:ZMod 8) = 1 ∨ (a:ZMod 8) = 3 ∨ (a:ZMod 8) = 5 ∨ (a:ZMod 8) = 7 := by
      rw [←ZMod.intCast_mod]
      rcases (show a % (↑(8:ℕ):ℤ) = 1 ∨ a % (↑(8:ℕ):ℤ) = 3 ∨ a % (↑(8:ℕ):ℤ) = 5 ∨
        a % (↑(8:ℕ):ℤ) = 7 by norm_num; omega) with e|e|e|e <;> rw [e] <;> decide +kernel
    rcases hz with h|h|h|h <;> rw [h] <;> decide +kernel
  intro he
  have hc : ((a^2-10*b^2:ℤ):ZMod 8)=5 := by
    rw [←ZMod.intCast_mod,show (a^2-10*b^2)%↑(8:ℕ)=5 from he]
    decide +kernel
  push_cast at hc
  rw [h] at hc
  exact (show ∀ x : ZMod 8, 1-10*x^2≠5 by decide +kernel) _ hc

#print axioms direct_prime
#print axioms unit_value
#print axioms unit_obstruction
end TwoLong
