import NormUnit
import MixedLift

namespace Hundred
open Polynomial

theorem length_parity (s : List ℕ) (hs : ∀ n ∈ s, 2 ≤ n) (hr : 4 ≤ s.length)
    (h : IsSquare (BinaryPath.M (s.length-2)*(s.map (fun n => BinaryPath.M (n-1))).prod)) :
    Odd ((s.map fun n => n-1).sum) := by
  let R := BinaryPath.R
  let m := BinaryPath.M
  have hder : ∀ n : ℕ, 0 < n → (derivative (m n)).eval 0 = ((n-1:ℕ):ZMod 2) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      match n with
      | 0 => omega
      | 1 => intro _; simp [m,BinaryPath.M]
      | n+2 =>
        intro _
        unfold m at *
        rw [BinaryPath.M,derivative_add,derivative_mul,derivative_X]
        simp only [eval_add,eval_mul,eval_X,zero_mul,one_mul,add_zero,
          BinaryPath.constant,ih (n+1) (by omega) (by omega)]
        rw [show n+2-1 = n+1 by omega,show n+1-1=n by omega,Nat.cast_add,Nat.cast_one]
  have hprod : ∀ l : List ℕ, (∀ n ∈ l, 2 ≤ n) →
      ((l.map (fun n => m (n-1))).prod).eval 0 = 1 ∧
      (derivative (l.map (fun n => m (n-1))).prod).eval 0 =
        (((l.map (fun n : ℕ => n-1)).sum:ℕ):ZMod 2) - (l.length:ZMod 2) := by
    intro l
    induction l with
    | nil => simp
    | cons n l ih =>
      intro hc
      have hn := hc n (by simp)
      obtain ⟨h₁,h₂⟩ := ih (fun x hx => hc x (by simp [hx]))
      simp only [List.map_cons,List.prod_cons,derivative_mul,eval_add,eval_mul,h₁,h₂,
        hder (n-1) (by omega),show (m (n-1)).eval 0 = 1 from BinaryPath.constant _,
        List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      refine ⟨by ring,?_⟩
      have hcast := congrArg (fun z : ℕ => (z:ZMod 2)) (show n-1=(n-1-1)+1 by omega)
      simp only [Nat.cast_add,Nat.cast_one] at hcast
      linear_combination -hcast
  obtain ⟨H,H'⟩ := hprod s hs
  obtain ⟨a,ha⟩ := h
  have hd := congrArg (fun f : BinaryPath.R => (derivative f).eval 0) ha
  change (derivative (m (s.length-2)*(s.map (fun n => m (n-1))).prod)).eval 0 =
    (derivative (a*a)).eval 0 at hd
  rw [←sq,derivative_sq,show C (2:ZMod 2)=0 by rw [show (2:ZMod 2)=0 by decide,map_zero],
    zero_mul,zero_mul,eval_zero,derivative_mul,eval_add,eval_mul,eval_mul,
    H,H',hder _ (by omega),show (m (s.length-2)).eval 0=1 from BinaryPath.constant _] at hd
  have hcast := congrArg (fun z : ℕ => (z:ZMod 2)) (show s.length = (s.length-2-1)+3 by omega)
  simp only [Nat.cast_add,Nat.cast_ofNat] at hcast
  have htwo : (2:ZMod 2)=0 := by decide
  have he : (((s.map (fun n : ℕ => n-1)).sum:ℕ):ZMod 2) = 1 := by
    linear_combination hd+hcast+htwo
  apply Nat.odd_iff.mpr
  exact (ZMod.natCast_eq_natCast_iff' _ 1 2).mp he

theorem energy_obstruction (k q : ℕ) (hq : Odd q) (x y : ℚ)
    (he : x^2-2*y^2 =
        ((total k:ℚ) / (125^(2*k+2) * 2^(2*k+8))) * (9/10)^q) : False := by
  let D : ℚ := 125^(2*k+2) * 2^(2*k+8) * 10^q
  have hd : D ≠ 0 := by unfold D; positivity
  apply no_norm (2*k+8+q) (total k * (125:ℤ)^(2*k+2)*9^q*5^q)
    (obstruction k q hq) (D*x) (D*y)
  push_cast
  rw [show (D*x)^2-2*(D*y)^2 = D^2*(x^2-2*y^2) by ring,he]
  unfold D
  rw [div_pow,pow_add,show (10:ℚ) = 2*5 by norm_num,mul_pow]
  rw [show ((2:ℚ)*5)^q = 2^q * 5^q by rw [←mul_pow]]
  field_simp
  ring

theorem rational_eval {P : ℤ[X]} (hn : CenterDegree.norm P) (s : ℤ) (hs : s ≠ 0)
    (k q : ℕ) (hq : Odd q)
    (he : P.eval₂ (Int.castRingHom ℚ) (100*(s:ℚ)^2) =
      (100*(s:ℚ)^2)^P.natDegree * ((total k:ℚ) / (125^(2*k+2) * 2^(2*k+8))) * (9/10)^q) :
    False := by
  obtain ⟨G,H,hP⟩ := hn
  let u : ℚ := 10*s
  have hu : u ≠ 0 := by unfold u; positivity
  let g := G.eval₂ (Int.castRingHom ℚ) (100*(s:ℚ)^2)
  let h := H.eval₂ (Int.castRingHom ℚ) (100*(s:ℚ)^2)
  have hval := congrArg (eval₂ (Int.castRingHom ℚ) (100*(s:ℚ)^2)) hP
  simp only [eval₂_sub,eval₂_mul,eval₂_pow,eval₂_X,eval₂_ofNat] at hval
  rw [he,show (100*(s:ℚ)^2)=u^2 by unfold u; ring] at hval
  apply energy_obstruction k q hq (u^(P.natDegree%2)*g/u^P.natDegree)
    (u^((P.natDegree+1)%2)*h/u^P.natDegree)
  rw [div_pow,div_pow,←mul_div_assoc,←sub_div,div_eq_iff (pow_ne_zero _ (pow_ne_zero _ hu))]
  have hp (i : ℕ) : (u^i)^2=(u^2)^i := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  rw [mul_pow (u^(P.natDegree%2)) g, mul_pow (u^((P.natDegree+1)%2)) h,hp (P.natDegree%2),hp ((P.natDegree+1)%2),hp P.natDegree]
  unfold h g
  rw [show u^2=100*(s:ℚ)^2 by unfold u; ring] at hval ⊢
  linear_combination -hval

end Hundred
#print axioms Hundred.length_parity
#print axioms Hundred.rational_eval
