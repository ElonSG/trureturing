import SpiderNorm
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace SpiderThree
open Polynomial

abbrev F := ZMod 3

private theorem anisotropic (a b : F) (h : a^2+b^2=0) : a=0 ∧ b=0 := by
  have claim : ∀ x y : F, x^2+y^2=0 → x=0 ∧ y=0 := by decide +kernel
  exact claim a b h

theorem no_odd_shift (A B C U : F[X]) {j : ℕ}
    (hC : C.coeff 0 ≠ 0) (hU : U.coeff 0 = 1)
    (h : X^(2*j+1)*C = A^2+U*B^2) : False := by
  induction j generalizing A B with
  | zero =>
    have h0 := congrArg (fun Q : F[X] => Q.coeff 0) h
    simp [sq,hU] at h0
    obtain ⟨ha,hb⟩ := anisotropic (A.coeff 0) (B.coeff 0) (by simpa [sq] using h0.symm)
    obtain ⟨A',hA'⟩ := X_dvd_iff.mpr ha
    obtain ⟨B',hB'⟩ := X_dvd_iff.mpr hb
    rw [hA',hB',Nat.mul_zero,zero_add,pow_one] at h
    have he : X*C=X*(X*(A'^2+U*B'^2)) := by
      rw [h]
      ring
    have hf := mul_left_cancel₀ (show (X:F[X])≠0 by simp) he
    exact hC (X_dvd_iff.mp ⟨_,hf⟩)
  | succ j ih =>
    have h0 := congrArg (fun Q : F[X] => Q.coeff 0) h
    have hp : (X^(2*(j+1)+1):F[X]).coeff 0 = 0 := by
      rw [coeff_zero_eq_eval_zero,eval_pow,eval_X,zero_pow (by omega)]
    simp only [mul_coeff_zero,hp,zero_mul,coeff_add,hU,one_mul,sq] at h0
    obtain ⟨ha,hb⟩ := anisotropic (A.coeff 0) (B.coeff 0) (by simpa [sq] using h0.symm)
    obtain ⟨A',hA'⟩ := X_dvd_iff.mpr ha
    obtain ⟨B',hB'⟩ := X_dvd_iff.mpr hb
    rw [hA',hB'] at h
    have he : X^2*(X^(2*j+1)*C)=X^2*(A'^2+U*B'^2) := by
      rw [←mul_assoc,←pow_add,show 2+(2*j+1)=2*(j+1)+1 by omega,h]
      ring
    exact ih A' B' (mul_left_cancel₀ (pow_ne_zero _ (by simp)) he)

/-- A root of odd multiplicity at one over the field with three elements
excludes both proposed norm forms over the integers. -/
theorem norm_impossible (P : ℤ[X]) (j : ℕ) (C : F[X]) (hC : C.coeff 0 ≠ 0)
    (hP : (P.map (Int.castRingHom F)).comp (1+X) = X^(2*j+1)*C) :
    ¬ ∃ A B : ℤ[X], P = X^(P.natDegree%2) * A^2 - 2 * X^((P.natDegree+1)%2) * B^2 := by
  rintro ⟨A,B,h⟩
  let a := (A.map (Int.castRingHom F)).comp (1+X)
  let b := (B.map (Int.castRingHom F)).comp (1+X)
  have hm := congrArg (fun Q : ℤ[X] => (Q.map (Int.castRingHom F)).comp (1+X)) h
  change _ = _ at hm
  rw [hP] at hm
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,map_X,
    sub_comp,mul_comp,pow_comp,X_comp] at hm
  have htwo : ((2:ℤ[X]).map (Int.castRingHom F)).comp (1+X) = -1 := by
    change ((Polynomial.C (2:ℤ)).map (Int.castRingHom F)).comp (1+X) = _
    rw [map_C,C_comp]
    have h2 : (Int.castRingHom F) 2 = -1 := by decide
    rw [h2,map_neg,map_one]
  rw [htwo] at hm
  change X^(2*j+1)*C = (1+X)^(P.natDegree%2)*a^2 - (-1)*(1+X)^((P.natDegree+1)%2)*b^2 at hm
  rcases Nat.even_or_odd P.natDegree with he | ho
  · have he := Nat.even_iff.mp he
    rw [he, show (P.natDegree+1)%2=1 by omega] at hm
    apply no_odd_shift a b C (1+X) hC (by simp)
    linear_combination hm
  · have ho := Nat.odd_iff.mp ho
    rw [ho, show (P.natDegree+1)%2=0 by omega] at hm
    apply no_odd_shift b a C (1+X) hC (by simp)
    linear_combination hm

#print axioms norm_impossible
end SpiderThree
