import SpiderNorm
import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.LegendreSymbol.Basic

namespace CenterDegree
open Polynomial

def norm (P : ℤ[X]) : Prop :=
  ∃ A B : ℤ[X], P = X^(P.natDegree%2) * A^2 - 2 * X^((P.natDegree+1)%2) * B^2

private theorem odd_root {F : Type} [Field F] (z : F) (a b k : ℕ)
    {A B Q : F[X]} (hq : Q.eval z ≠ 0)
    (hs : ∀ x y : F, z^a*x^2 - 2*z^b*y^2=0 → x=0 ∧ y=0)
    (h : X^a * A^2 - 2 * X^b * B^2 = (X-C z)^(2*k+1) * Q) : False := by
  induction k generalizing A B with
  | zero =>
    have hz : z^a*A.eval z ^ 2 - 2*z^b*B.eval z ^ 2 = 0 := by
      simpa using congrArg (eval z) h
    obtain ⟨ha,hb⟩ := hs _ _ hz
    obtain ⟨A',hA⟩ := dvd_iff_isRoot.mpr (show A.IsRoot z from ha)
    obtain ⟨B',hB⟩ := dvd_iff_isRoot.mpr (show B.IsRoot z from hb)
    have eqn : Q = (X-C z)*(X^a*A'^2 - 2*X^b*B'^2) := by
      apply mul_left_cancel₀ (X_sub_C_ne_zero z)
      rw [hA,hB] at h
      linear_combination -h
    exact hq (by simp [eqn])
  | succ k ih =>
    have hz : z^a*A.eval z ^ 2 - 2*z^b*B.eval z ^ 2 = 0 := by
      simpa using congrArg (eval z) h
    obtain ⟨ha,hb⟩ := hs _ _ hz
    obtain ⟨A',hA⟩ := dvd_iff_isRoot.mpr (show A.IsRoot z from ha)
    obtain ⟨B',hB⟩ := dvd_iff_isRoot.mpr (show B.IsRoot z from hb)
    apply ih (A:=A') (B:=B')
    apply mul_left_cancel₀ (pow_ne_zero 2 (X_sub_C_ne_zero z))
    rw [hA,hB, show 2*(k+1)+1=2+(2*k+1) by omega, pow_add] at h
    linear_combination h

private theorem odd_reduction {F : Type} [Field F] {P : ℤ[X]}
    (z : F) (e k : ℕ) (Q : F[X]) (hq : Q.eval z ≠ 0)
    (hs : ∀ x y : F, z^(e+P.natDegree%2)*x^2 - 2*z^(e+(P.natDegree+1)%2)*y^2=0 → x=0 ∧ y=0)
    (h : X^e * P.map (Int.castRingHom F) = (X-C z)^(2*k+1)*Q) : ¬ norm P := by
  rintro ⟨A,B,hP⟩
  let f := Int.castRingHom F
  have hm := congrArg (Polynomial.map f) hP
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X] at hm
  rw [show (2 : ℤ[X]) = (2:ℕ) by norm_num, Polynomial.map_natCast, Nat.cast_ofNat] at hm
  change X^e * P.map f = _ at h
  rw [hm] at h
  apply odd_root z _ _ k hq hs (A:=A.map f) (B:=B.map f)
  rw [pow_add,pow_add]
  linear_combination h

private theorem mod_three {P : ℤ[X]} (e k : ℕ) (Q : (ZMod 3)[X])
    (hq : Q.eval 1 ≠ 0)
    (h : X^e * P.map (Int.castRingHom (ZMod 3)) = (X-1)^(2*k+1)*Q) : ¬ norm P := by
  apply odd_reduction 1 e k Q hq _ (by simpa using h)
  have hs : ∀ x y : ZMod 3, x^2 - 2*y^2 = 0 → x=0 ∧ y=0 := by decide
  simpa using hs

theorem star_or_leaves {P : ℤ[X]} (v k : ℕ)
    (h : P.map (Int.castRingHom (ZMod 3)) = X^v * (X-1)^(2*k+1)) : ¬ norm P := by
  apply mod_three 0 k (X^v) (by simp)
  rw [h,pow_zero,one_mul,mul_comm]

theorem all_long {P : ℤ[X]} (d j : ℕ) (hd : 2 ≤ d) (he : Even d)
    (h : X^(d+1-P.natDegree) * P.map (Int.castRingHom (ZMod 3)) =
      X^(P.natDegree-(d+1)) * (X-1)^(d-1) * ((X-1)^2-(j : (ZMod 3)[X]))) :
    ¬ norm P := by
  obtain ⟨k,hk⟩ := he
  by_cases hj : (j : ZMod 3) = 0
  · have h0 : (j : (ZMod 3)[X]) = 0 := by
      simpa using congrArg (C : ZMod 3 →+* (ZMod 3)[X]) hj
    rw [h0,sub_zero,mul_assoc,←pow_add,show d-1+2=2*k+1 by omega,mul_comm (X^(P.natDegree-(d+1)))] at h
    exact mod_three (d+1-P.natDegree) k (X^(P.natDegree-(d+1))) (by simp) h
  · apply mod_three (d+1-P.natDegree) (k-1)
      (X^(P.natDegree-(d+1))*((X-1)^2-(j : (ZMod 3)[X]))) (by simpa using hj)
    rw [show 2*(k-1)+1=d-1 by omega]
    rw [h,mul_comm (X^(P.natDegree-(d+1))),mul_assoc]

private theorem nonsquare {F : Type} [Field F] (z : F) (hz : z ≠ 0)
    (h : ¬ IsSquare (2*z)) (n : ℕ) :
    ∀ x y : F, z^(n%2)*x^2 - 2*z^((n+1)%2)*y^2=0 → x=0 ∧ y=0 := by
  intro x y he
  have hy : y = 0 := by
    by_contra hy
    apply h
    rcases Nat.even_or_odd n with hn | hn
    · rw [Nat.even_iff] at hn
      rw [hn, show (n+1)%2=1 by omega, pow_zero, pow_one] at he
      refine ⟨x/y,?_⟩
      field_simp
      linear_combination -he
    · rw [Nat.odd_iff] at hn
      rw [hn, show (n+1)%2=0 by omega, pow_zero, pow_one] at he
      refine ⟨z*x/y,?_⟩
      field_simp
      linear_combination -he
  rw [hy] at he
  simp [hz] at he
  exact ⟨he,hy⟩

theorem prime_star {P : ℤ[X]} (p : ℕ) [Fact p.Prime] (hp : 7 ≤ p)
    (hp4 : p%4=3) (v : ℕ)
    (h : P.map (Int.castRingHom (ZMod p)) = X^v * (X-C (-288))) : ¬ norm P := by
  have h24 : (24 : ZMod p) ≠ 0 := by
    intro he
    rw [show (24 : ZMod p) = (24 : ℕ) by norm_num, ZMod.natCast_eq_zero_iff] at he

    have hle := Nat.le_of_dvd (show 0 < 24 by decide) he
    interval_cases p <;> norm_num at hp4 <;> norm_num at he
  have hs : ¬ IsSquare (2*(-288 : ZMod p)) := by
    intro he
    apply (ZMod.exists_sq_eq_neg_one_iff.mp (show IsSquare (-1 : ZMod p) from ?_)) hp4
    obtain ⟨x,hx⟩ := he
    refine ⟨x/24,?_⟩
    field_simp
    linear_combination hx
  have hz : (-288 : ZMod p) ≠ 0 := by
    intro he
    apply hs
    rw [he,mul_zero]
    exact ⟨0,by simp⟩
  apply odd_reduction (-288 : ZMod p) 0 0 (X^v) (by simp [hz]) (by simpa using nonsquare _ hz hs P.natDegree)
  rw [h,pow_zero,one_mul,mul_comm]
  simp

theorem center_weights (a : ℕ) (ha : a%3=1) :
    (2*(a^2+4))%3=1 := by
  rw [Nat.mul_mod, Nat.add_mod, Nat.pow_mod, ha]

theorem leaf_weights (t : ℕ) :
    (10*t^2)%3 = if t%3=0 then 0 else 1 := by
  have h : t%3=0 ∨ t%3=1 ∨ t%3=2 := by omega
  rw [Nat.mul_mod, Nat.pow_mod]
  rcases h with h | h | h <;> norm_num [h]

open Matrix
open D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation

theorem irrational {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ht : G.IsAcyclic) (h : (diminishedSomborMatrix G).IsHermitian)
    (D : ℕ) (hD : 0 < D) (i j : Fin n) (he : G.Adj i j) (q : ℕ)
    (hw : D ^ 2 * (G.degree i ^ 2 + G.degree j ^ 2) =
      2 * (G.degree i + G.degree j) ^ 2 * q)
    (P : ℤ[X]) (d : ℕ) (hp : P.Monic) (h0 : P.coeff 0 ≠ 0)
    (hc : (∏ i, (X - C ((D:ℝ) / Real.sqrt 2 * h.eigenvalues i))) =
      (X:ℝ[X])^d * (P.map (algebraMap ℤ ℝ)).comp (X^2))
    (hcase : (∃ v k : ℕ, P.map (Int.castRingHom (ZMod 3)) = X^v * (X-1)^(2*k+1)) ∨
      (∃ a b : ℕ, 2 ≤ a ∧ Even a ∧ X^(a+1-P.natDegree) * P.map (Int.castRingHom (ZMod 3)) =
        X^(P.natDegree-(a+1)) * (X-1)^(a-1) * ((X-1)^2-(b : (ZMod 3)[X]))) ∨
      (∃ (p : ℕ) (_ : Fact p.Prime) (v : ℕ), 7 ≤ p ∧ p%4=3 ∧
        P.map (Int.castRingHom (ZMod p)) = X^v * (X-C (-288)))) :
    Irrational (diminishedSomborEnergy G) := by
  by_contra hn
  have hg := ForestTransfer.norm_form_div_sqrt G ht h hn D hD i j he q hw P d hp h0 hc
  rcases hcase with ⟨v,k,hv⟩ | ⟨a,b,ha,hb,heq⟩ | ⟨p,hprime,v,hp',hp4,heq⟩
  · exact star_or_leaves v k hv hg
  · exact all_long a b ha hb heq hg
  · exact prime_star p hp' hp4 v heq hg

#print axioms all_long
#print axioms star_or_leaves
#print axioms prime_star
#print axioms center_weights
#print axioms leaf_weights
#print axioms irrational
end CenterDegree
