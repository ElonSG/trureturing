import Complete

namespace Hundred
open Polynomial

/-- The determinant of a uniform chain with diagonal d and edge square w. -/
def uniform (d w : ℚ) : ℕ → ℚ
  | 0 => 1
  | 1 => d
  | n+2 => d*uniform d w (n+1) - w*uniform d w n

theorem uniform_equal (n : ℕ) :
    uniform (112/125) (9/100) n = (core n:ℚ)/250^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => norm_num [uniform,core]
    | 1 => norm_num [uniform,core]
    | n+2 =>
      rw [uniform,core, ih (n+1) (by omega),ih n (by omega)]
      push_cast
      rw [pow_succ,pow_succ]
      field_simp
      ring

def center (n : ℕ) : ℚ :=
  (112/125-9/80)^2 * uniform (112/125) (9/100) (n+2)
  - 2*(112/125-9/80)*(9/100)*uniform (112/125) (9/100) (n+1)
  + (9/100)^2 * uniform (112/125) (9/100) n

theorem scaled_center (k : ℕ) (hk : 0 < k) :
    center (2*k-2) = (total k:ℚ)/(125^(2*k+2)*2^(2*k+8)) := by
  unfold center total
  rw [show 2*k-2+2 = 2*k by omega, show 2*k-2+1 = 2*k-1 by omega,
    uniform_equal,uniform_equal,uniform_equal]
  push_cast
  let n := 2*k-2
  rw [show 2*k-1=n+1 by omega,show 2*k=n+2 by omega,show n+2+2=n+4 by omega,
    show n+2+8=n+10 by omega,show n+2-2=n by omega]
  rw [pow_succ,pow_add,pow_add,pow_add]
  rw [show (250:ℚ)^n = (125:ℚ)^n*2^n by rw [←mul_pow]; norm_num]
  field_simp
  ring

theorem exclusion {P : ℤ[X]} (hn : CenterDegree.norm P) (s : ℤ) (hs : s ≠ 0)
    (l : List ℕ) (hl : ∀ n ∈ l, 2 ≤ n) (hr : 4 ≤ l.length) (heven : Even l.length)
    (h_binary : IsSquare (BinaryPath.M (l.length-2)*(l.map (fun n => BinaryPath.M (n-1))).prod))
    (h_center : P.eval₂ (Int.castRingHom ℚ) (100*(s:ℚ)^2) =
        (100*(s:ℚ)^2)^P.natDegree * center (l.length-4) * (9/10)^((l.map fun n => n-1).sum)) :
    False := by
  obtain ⟨j,hj⟩ := heven
  let k := j-1
  have hk : 0 < k := by unfold k; omega
  have hk' : l.length-4=2*k-2 := by unfold k; omega
  rw [hk',scaled_center k hk] at h_center
  exact rational_eval hn s hs k _ (length_parity l hl hr h_binary) h_center

end Hundred
#print axioms Hundred.exclusion
