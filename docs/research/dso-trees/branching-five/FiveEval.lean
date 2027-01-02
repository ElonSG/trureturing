import FiveLayer
import MixedLift

namespace FiveLayer
open Polynomial

theorem no_value (n e q : ℕ) (h : Odd (e+3*n+q)) (c : ℤ) (hc : ¬ 5 ∣ c)
    (x y : ℚ) (he : x^2-2*y^2=5^e*c/2000^n*(9/10)^q) : False := by
  let D := (2000:ℚ)^n*10^q
  have hn : ¬ 5 ∣ c*(16:ℤ)^n*2^q*9^q := by
    intro hd
    have hd₁ := FiveNorm.prime5.dvd_or_dvd hd
    have hd₂ := FiveNorm.prime5.dvd_or_dvd (hd₁.resolve_right
      (fun hl => (by decide : ¬ (5:ℤ) ∣ 9) (FiveNorm.prime5.dvd_of_dvd_pow hl)))
    have hd₃ := FiveNorm.prime5.dvd_or_dvd (hd₂.resolve_right
      (fun hl => (by decide : ¬ (5:ℤ) ∣ 2) (FiveNorm.prime5.dvd_of_dvd_pow hl)))
    exact hc (hd₃.resolve_right (fun hl => (by decide : ¬ (5:ℤ) ∣ 16)
      (FiveNorm.prime5.dvd_of_dvd_pow hl)))
  apply FiveNorm.no_norm _ h _ hn (D*x) (D*y)
  push_cast
  rw [show (D*x)^2-2*(D*y)^2=D^2*(x^2-2*y^2) by ring,he]
  unfold D
  rw [div_pow,show (2000:ℚ)=5^3*16 by norm_num,show (10:ℚ)=5*2 by norm_num,
    mul_pow (5^3) 16,mul_pow 5 2,pow_add,pow_add,pow_mul]
  field_simp

theorem no_polynomial {P : ℤ[X]} (hn : CenterDegree.norm P) (s : ℤ) (hs : s ≠ 0)
    (n e q : ℕ) (h : Odd (e+3*n+q)) (c : ℤ) (hc : ¬ 5 ∣ c)
    (he : P.eval₂ (Int.castRingHom ℚ) (100*(s:ℚ)^2) =
      (100*(s:ℚ)^2)^P.natDegree * (5^e*c / 2000^n) * (9/10)^q) : False := by
  obtain ⟨G,H,hP⟩ := hn
  let u : ℚ := 10*s
  have hu : u ≠ 0 := by unfold u; positivity
  let g := G.eval₂ (Int.castRingHom ℚ) (100*(s:ℚ)^2)
  let h' := H.eval₂ (Int.castRingHom ℚ) (100*(s:ℚ)^2)
  have hval := congrArg (eval₂ (Int.castRingHom ℚ) (100*(s:ℚ)^2)) hP
  simp only [eval₂_sub,eval₂_mul,eval₂_pow,eval₂_X,eval₂_ofNat] at hval
  rw [he,show (100*(s:ℚ)^2)=u^2 by unfold u; ring] at hval
  apply no_value n e q h c hc (u^(P.natDegree%2)*g/u^P.natDegree)
    (u^((P.natDegree+1)%2)*h'/u^P.natDegree)
  rw [div_pow,div_pow,←mul_div_assoc,←sub_div,div_eq_iff (pow_ne_zero _ (pow_ne_zero _ hu))]
  have hp (i : ℕ) : (u^i)^2=(u^2)^i := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  rw [mul_pow (u^(P.natDegree%2)) g, mul_pow (u^((P.natDegree+1)%2)) h',hp (P.natDegree%2),
    hp ((P.natDegree+1)%2),hp P.natDegree]
  unfold h' g
  rw [show u^2=100*(s:ℚ)^2 by unfold u; ring] at hval ⊢
  linear_combination -hval

variable {V I : Type} [Fintype V] [DecidableEq V]

theorem obstruction {P : ℤ[X]} (s : ℤ) (hs : s ≠ 0)
    (b a : V → ℕ) (ends : Finset I → Finset V) (S : Finset (Finset I)) (e q : ℕ)
    (h₁ : ∀ J ∈ S, e ≤ exponent b a ends J) (h₂ : ¬ 5 ∣ lowest b a ends S e)
    (h₃ : Odd (e + 3*Fintype.card V + q))
    (h₄ : P.eval₂ (Int.castRingHom ℚ) (100*(s:ℚ)^2) =
      (100*(s:ℚ)^2)^P.natDegree *
       (((∑ J ∈ S,term b a ends J : ℤ):ℚ)/2000^(Fintype.card V))*(9/10)^q) :
    ¬ CenterDegree.norm P := by
  intro hP
  obtain ⟨c,hc,he⟩ := minimum b a ends S e h₁ h₂
  rw [he,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at h₄
  exact no_polynomial hP s hs _ _ _ h₃ c hc h₄

end FiveLayer
#print axioms FiveLayer.obstruction
