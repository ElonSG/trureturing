import SpiderNorm
import EdgeScale
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

namespace FourArms
open Polynomial

private theorem odd_root {A B Q : (ZMod 3)[X]} (a b k : ℕ)
    (hq : Q.eval 1 ≠ 0)
    (h : X^a * A^2 - 2 * X^b * B^2 = (X-1)^(2*k+1) * Q) : False := by
  induction k generalizing A B with
  | zero =>
    have hz : A.eval 1 ^ 2 - 2 * B.eval 1 ^ 2 = 0 := by
      simpa using congrArg (eval (1 : ZMod 3)) h
    have hr : ∀ x y : ZMod 3, x ^ 2 - 2 * y ^ 2 = 0 → x=0 ∧ y=0 := by decide
    obtain ⟨ha,hb⟩ := hr _ _ hz
    obtain ⟨A', hA⟩ : X-1 ∣ A := by simpa using (dvd_iff_isRoot.mpr (show A.IsRoot 1 from ha))
    obtain ⟨B', hB⟩ : X-1 ∣ B := by simpa using (dvd_iff_isRoot.mpr (show B.IsRoot 1 from hb))
    have eqn : Q = (X-1)*(X^a*A'^2 - 2*X^b*B'^2) := by
      apply mul_left_cancel₀ (show (X-1 : (ZMod 3)[X]) ≠ 0 by simpa using X_sub_C_ne_zero (1 : ZMod 3))
      rw [hA,hB] at h
      linear_combination -h
    exact hq (by simp [eqn])
  | succ k ih =>
    have hz : A.eval 1 ^ 2 - 2 * B.eval 1 ^ 2 = 0 := by
      simpa using congrArg (eval (1 : ZMod 3)) h
    have hr : ∀ x y : ZMod 3, x ^ 2 - 2 * y ^ 2 = 0 → x=0 ∧ y=0 := by decide
    obtain ⟨ha,hb⟩ := hr _ _ hz
    obtain ⟨A', hA⟩ : X-1 ∣ A := by simpa using (dvd_iff_isRoot.mpr (show A.IsRoot 1 from ha))
    obtain ⟨B', hB⟩ : X-1 ∣ B := by simpa using (dvd_iff_isRoot.mpr (show B.IsRoot 1 from hb))
    apply ih (A:=A') (B:=B')
    apply mul_left_cancel₀ (show (X-1 : (ZMod 3)[X]) ^ 2 ≠ 0 by
      exact pow_ne_zero _ (by simpa using X_sub_C_ne_zero (1 : ZMod 3)))
    rw [hA,hB, show 2*(k+1)+1=2+(2*k+1) by omega, pow_add] at h
    linear_combination h

def norm (P : ℤ[X]) : Prop :=
  ∃ A B : ℤ[X], P = X^(P.natDegree%2) * A^2 - 2 * X^((P.natDegree+1)%2) * B^2

theorem no_direct {P : ℤ[X]} (j : ℕ) (hj : j ≤ 4)
    (h : X^(5-P.natDegree) * P.map (Int.castRingHom (ZMod 3)) =
      X^(P.natDegree-5) * (X-1)^3 * ((X-1)*(X-4) - (j : (ZMod 3)[X]))) :
    ¬ norm P := by
  rintro ⟨A,B,hP⟩
  let f := Int.castRingHom (ZMod 3)
  have he : X^(5-P.natDegree + P.natDegree%2) * (A.map f)^2 -
      2 * X^(5-P.natDegree + (P.natDegree+1)%2) * (B.map f)^2 =
      X^(P.natDegree-5) * (X-1)^3 * ((X-1)*(X-4) - (j : (ZMod 3)[X])) := by
    have hm := congrArg (Polynomial.map f) hP
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X] at hm
    rw [show (2 : ℤ[X]) = (2:ℕ) by norm_num, Polynomial.map_natCast, Nat.cast_ofNat] at hm
    change X^(5-P.natDegree) * P.map f = _ at h
    rw [hm] at h
    rw [pow_add, pow_add]
    exact (show _ = _ from by linear_combination h)
  have h4 : (4 : (ZMod 3)[X]) = 1 := by
    have hh := congrArg (C : ZMod 3 →+* (ZMod 3)[X]) (show (4 : ZMod 3) = 1 by decide)
    rw [show (4 : ZMod 3) = (4:ℕ) by norm_num, map_natCast, map_one, Nat.cast_ofNat] at hh
    exact hh
  rw [h4] at he
  by_cases h3 : j % 3 = 0
  · have h0 : (j : (ZMod 3)[X]) = 0 := by
      simpa using congrArg (C : ZMod 3 →+* (ZMod 3)[X])
        (show (j : ZMod 3) = 0 by interval_cases j <;> first | decide | omega)
    rw [h0] at he
    apply odd_root (Q := X^(P.natDegree-5)) (5-P.natDegree + P.natDegree%2) (5-P.natDegree + (P.natDegree+1)%2) 2 (by simp)
      (A:=A.map f) (B:=B.map f)
    linear_combination he
  · apply odd_root (Q := X^(P.natDegree-5)*((X-1)*(X-1) - (j : (ZMod 3)[X]))) (5-P.natDegree + P.natDegree%2) (5-P.natDegree + (P.natDegree+1)%2) 1
      (by simp; interval_cases j <;> first | decide | omega) (A:=A.map f) (B:=B.map f)
    linear_combination he

private theorem cancel_square (a b c t : ℤ) (ha : a ≠ 0)
    (hc : c = 1 ∨ c = 2) (h : a^2*b = c*t^2) : ∃ z : ℤ, b = c*z^2 := by
  have hd : a^2 ∣ (c*t)^2 := ⟨c*b, by linear_combination -c*h⟩
  obtain ⟨u,hu⟩ := (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hd
  have hz : c*b = u^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ha)
    linear_combination c*h + (c*t+a*u)*hu
  rcases hc with rfl | rfl
  · exact ⟨u, by simpa using hz⟩
  · have hd' : 2 ∣ u := by
      have hh : 2 ∣ u^2 := ⟨b,hz.symm⟩
      exact (Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime (2:ℤ).natAbs)).dvd_of_dvd_pow hh
    obtain ⟨z,hz'⟩ := hd'
    exact ⟨z, by rw [hz'] at hz; apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide); linear_combination hz⟩

private theorem no_factor {p c t v : ℤ} (hp : Prime p) (hc : ¬ p ∣ c)
    (hv : ¬ p ∣ v) (h : p*v = c*t^2) : False := by
  have hd : p ∣ c*t^2 := ⟨v,h.symm⟩
  obtain ⟨z,hz⟩ := hp.dvd_of_dvd_pow ((hp.dvd_or_dvd hd).resolve_left hc)
  rw [hz] at h
  apply hv
  exact ⟨c*z^2, mul_left_cancel₀ hp.ne_zero (by linear_combination h)⟩

private theorem direct_even (l w : ℕ) (hl : 1 ≤ l) (hb : l ≤ 4) (c t : ℤ)
    (hc : c = 1 ∨ c = 2)
    (h : 250^(4-l) * 225^w * (306*l) = c*t^2) : False := by
  obtain ⟨z,hz⟩ := cancel_square (15^w) (250^(4-l) * (306*l)) c t (by positivity) hc
    (by rw [show (225:ℤ) = 15^2 by norm_num, ← pow_mul, mul_comm 2 w, pow_mul] at h; linear_combination h)
  have hp : Prime (17:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  apply no_factor (v:=250^(4-l)*(18*l)) (c:=c) hp (by rcases hc with rfl | rfl <;> norm_num) _ (t:=z)
  · linear_combination hz
  · interval_cases l <;> norm_num

private theorem direct_two (l w u v : ℕ) (hl : 1 ≤ l) (hb : l ≤ 2) (c t : ℤ)
    (hc : c = 1 ∨ c = 2)
    (h : 250^(2-l) * 225^w * 25^2 *
      (306*l*(9+10*u)*(9+10*v) + 2500*((9+10*u)+(9+10*v))) = c*t^2) : False := by
  let a : ℤ := 9+10*u
  let b : ℤ := 9+10*v
  let d : ℤ := 306*l*a*b + 2500*(a+b)
  obtain ⟨z,hz⟩ := cancel_square (15^w * 25) (250^(2-l)*d) c t (by positivity) hc
    (by
      rw [show (225:ℤ) = 15^2 by norm_num, ← pow_mul, mul_comm 2 w, pow_mul] at h
      unfold d a b
      linear_combination h)
  rcases (show l=1 ∨ l=2 by omega) with rfl | rfl
  · unfold d at hz
    norm_num at hz
    have hp : Prime (5:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    obtain ⟨x,hx⟩ := cancel_square 5 (10*d) c z (by decide) hc (by unfold d; norm_num; linear_combination hz)
    apply no_factor (v:=2*d) (c:=c) hp (by rcases hc with rfl | rfl <;> norm_num) _ (t:=x)
    · linear_combination hx
    · intro hd
      have hh := Int.emod_eq_zero_of_dvd hd
      unfold d a b at hh
      simp only [Int.add_emod, Int.mul_emod, Int.emod_emod] at hh
      norm_num at hh
  · norm_num at hz
    unfold d at hz
    norm_num at hz
    rcases hc with rfl | rfl
    · have hh := congrArg (· % 5) hz
      unfold a b at hh
      simp only [Int.add_emod, Int.mul_emod, Int.pow_succ, Int.pow_zero, Int.emod_emod] at hh
      norm_num at hh
      have hv : z%5=0 ∨ z%5=1 ∨ z%5=2 ∨ z%5=3 ∨ z%5=4 := by omega
      rcases hv with hv | hv | hv | hv | hv <;> norm_num [hv] at hh
    · have ha : a%2=1 := by unfold a; omega
      have hb' : b%2=1 := by unfold b; omega
      have hh : (2*z^2)%8=4 := by
        rw [← hz]
        have h1 : (a*b)%2=1 := by rw [Int.mul_emod,ha,hb']; decide
        have h2 : (a+b)%2=0 := by omega
        rw [mul_assoc (612 : ℤ) a b]
        omega
      have hv : z%4=0 ∨ z%4=1 ∨ z%4=2 ∨ z%4=3 := by omega
      have hx : (2*z^2)%8=(2*(z%4)^2)%8 := by
        obtain ⟨k,hk⟩ : ∃ k : ℤ, z = z%4+4*k := ⟨z/4,by omega⟩
        have hi : 2*z^2 = 2*(z%4)^2 + 8*(2*k*(z%4)+4*k^2) := by linear_combination 2*(z+z%4+4*k)*hk
        omega
      rw [hx] at hh
      rcases hv with hv | hv | hv | hv <;> norm_num [hv] at hh

theorem direct {P : ℤ[X]}
    (h : (∃ l w : ℕ, 1 ≤ l ∧ l ≤ 4 ∧
      (-1)^P.natDegree * P.coeff 0 = 250^(4-l) * 225^w * (306*l)) ∨
    (∃ l w u v : ℕ, 1 ≤ l ∧ l ≤ 2 ∧
      (-1)^P.natDegree * P.coeff 0 = 250^(2-l) * 225^w * 25^2 *
        (306*l*(9+10*u)*(9+10*v) + 2500*((9+10*u)+(9+10*v))))) :
    ¬ norm P := by
  intro hp
  obtain ⟨t,ht⟩ := ForestTransfer.constant_obstruction hp
  have hc : (2:ℤ)^(P.natDegree%2) = 1 ∨ (2:ℤ)^(P.natDegree%2) = 2 := by
    have hh : P.natDegree%2=0 ∨ P.natDegree%2=1 := by omega
    rcases hh with hh | hh <;> simp [hh]
  rcases h with ⟨l,w,hl,hb,he⟩ | ⟨l,w,u,v,hl,hb,he⟩
  · exact direct_even l w hl hb _ t hc (he.symm.trans ht)
  · exact direct_two l w u v hl hb _ t hc (he.symm.trans ht)

theorem odd_long (l t : ℕ) (ht : Odd t) :
    ¬ Even (306 * l + 500 * (4-l) + 225 * t) := by
  rw [Nat.odd_iff] at ht
  rw [Nat.even_iff]
  omega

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
    (cases : (∃ k : ℕ, k ≤ 4 ∧ X^(5-P.natDegree) * P.map (Int.castRingHom (ZMod 3)) =
      X^(P.natDegree-5) * (X-1)^3 * ((X-1)*(X-4) - (k : (ZMod 3)[X]))) ∨
      ((∃ l w : ℕ, 1 ≤ l ∧ l ≤ 4 ∧
        (-1)^P.natDegree * P.coeff 0 = 250^(4-l) * 225^w * (306*l)) ∨
      (∃ l w u v : ℕ, 1 ≤ l ∧ l ≤ 2 ∧
        (-1)^P.natDegree * P.coeff 0 = 250^(2-l) * 225^w * 25^2 *
          (306*l*(9+10*u)*(9+10*v) + 2500*((9+10*u)+(9+10*v))))) ∨
      (1 ≤ P.natDegree ∧ ¬ Even (P.coeff (P.natDegree-1)))) :
    Irrational (diminishedSomborEnergy G) := by
  rcases cases with ⟨k,hk,hkP⟩ | hd | ⟨hm,ho⟩
  · by_contra hn
    exact no_direct k hk hkP (ForestTransfer.norm_form_div_sqrt G ht h hn D hD i j he q hw P d hp h0 hc)
  · by_contra hn
    exact direct hd (ForestTransfer.norm_form_div_sqrt G ht h hn D hD i j he q hw P d hp h0 hc)
  · exact ForestTransfer.irrational_of_odd_coeff_div_sqrt G ht h D hD i j he q hw P d hp h0 hc 1 (by decide) hm ho

#print axioms no_direct
#print axioms direct
#print axioms odd_long
#print axioms irrational
end FourArms
