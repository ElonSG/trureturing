import ModThree

namespace SpiderThree
open Polynomial
noncomputable section

private abbrev R : F[X] := X^2-1
private abbrev T : F[X] := 1+X
private abbrev W : F[X] := 2+X

/-- Matching polynomial of an arm of length k in the field of three elements.
The leaf edge has squared weight one and the other edges have squared weight zero. -/
def arm : ℕ → F[X]
  | 0 => 1
  | 1 => X
  | 2 => R
  | k+3 => X * arm (k+2)

private theorem arm_long (k : ℕ) : arm (k+2) = X^k*R := by
  induction k with
  | zero => simp [arm]
  | succ k ih =>
    change X*arm (k+2) = X^(k+1)*R
    rw [ih,pow_succ']
    ring

private def short (k : ℕ) : F := if k=0 then 1 else 0

private theorem arm_near (k : ℕ) : X*arm (k+1) = X^k*(R+C (short k)) := by
  cases k with
  | zero => simp [arm,short,sq]
  | succ k => rw [arm_long, pow_succ']; simp [short, mul_assoc]

/-- The center is free, or is matched to the first vertex of one of the four arms. -/
def fourArm (a b c d : ℕ) : F[X] :=
  X*arm (a+2)*arm (b+2)*arm (c+2)*arm (d+2)
  - arm (a+1)*arm (b+2)*arm (c+2)*arm (d+2)
  - arm (a+2)*arm (b+1)*arm (c+2)*arm (d+2)
  - arm (a+2)*arm (b+2)*arm (c+1)*arm (d+2)
  - arm (a+2)*arm (b+2)*arm (c+2)*arm (d+1)

theorem fourArm_identity (a b c d : ℕ) :
    X*fourArm a b c d =
    X^(a+b+c+d)*R^3*(R^2-C (short a+short b+short c+short d)) := by
  have hfour : (1+1+1+1 : F[X]) = 1 := by
    have h : (1+1+1+1 : F) = 1 := by decide +kernel
    simpa only [map_add,map_one] using congrArg (Polynomial.C : F →+* F[X]) h
  simp only [fourArm,mul_sub,arm_long,pow_add,map_add]
  calc
    _ = X*(X*(X^a*R)*(X^b*R)*(X^c*R)*(X^d*R))
        - (X*arm (a+1))*(X^b*R)*(X^c*R)*(X^d*R)
        - (X^a*R)*(X*arm (b+1))*(X^c*R)*(X^d*R)
        - (X^a*R)*(X^b*R)*(X*arm (c+1))*(X^d*R)
        - (X^a*R)*(X^b*R)*(X^c*R)*(X*arm (d+1)) := by ring
    _ = X^a*X^b*X^c*X^d*R^3*((X^2-(1+1+1+1))*R-
          (C (short a)+C (short b)+C (short c)+C (short d))) := by rw [arm_near,arm_near,arm_near,arm_near]; ring
    _ = _ := by rw [hfour]; ring

private theorem odd_at_one (u : ℕ) (j : F) :
    ∃ k : ℕ, ∃ Q : F[X], Q.coeff 0 ≠ 0 ∧
      (X^u*R^3*(R^2-C j)).comp T = X^(2*k+1)*Q := by
  have hR : R.comp T = X*W := by
    simp only [sub_comp,pow_comp,X_comp,one_comp]
    ring
  simp only [mul_comp,pow_comp,X_comp,sub_comp,C_comp,hR]
  by_cases hj : j=0
  · refine ⟨2,T^u*W^5,?_⟩
    constructor
    · simp only [coeff_zero_eq_eval_zero,eval_mul,eval_pow,eval_add,eval_one,eval_X,eval_ofNat,
        add_zero, one_pow, one_mul]
      decide +kernel
    · rw [hj,map_zero,sub_zero]
      ring
  · refine ⟨1,T^u*W^3*((X*W)^2-C j),?_⟩
    constructor
    · simp only [coeff_zero_eq_eval_zero,eval_mul,eval_pow,eval_add,eval_one,eval_X,eval_ofNat,
        add_zero,one_pow,one_mul,eval_sub,eval_C,zero_mul,zero_pow (by decide : 2 ≠ 0),zero_sub]
      exact mul_ne_zero (pow_ne_zero _ (by decide +kernel)) (neg_ne_zero.mpr hj)
    · ring

/-- The four-arm polynomial modulo three is incompatible with either integral norm form. -/
theorem fourArm_norm_impossible (P : ℤ[X]) (d a b c e : ℕ)
    (hFour : (X:F[X])^d*(P.map (Int.castRingHom F)).comp (X^2) = fourArm a b c e) :
    ¬ ∃ A B : ℤ[X], P = X^(P.natDegree%2)*A^2-2*X^((P.natDegree+1)%2)*B^2 := by
  rintro ⟨A,B,h⟩
  have hs := congrArg (fun Q : ℤ[X] => (Q.map (Int.castRingHom F)).comp (X^2)) h
  have htwo : ((2:ℤ[X]).map (Int.castRingHom F)).comp (X^2) = -1 := by
    change ((C (2:ℤ)).map (Int.castRingHom F)).comp (X^2) = _
    rw [map_C,C_comp]
    have h2 : (Int.castRingHom F) 2 = -1 := by decide +kernel
    rw [h2,map_neg,map_one]
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X,
    sub_comp,mul_comp,pow_comp,X_comp] at hs
  rw [htwo] at hs
  let a' := (A.map (Int.castRingHom F)).comp (X^2)
  let b' := (B.map (Int.castRingHom F)).comp (X^2)
  have hpw (k : ℕ) : ((X:F[X])^2)^k = (X^k)^2 := by rw [←pow_mul, Nat.mul_comm 2, pow_mul]
  have hsq : (P.map (Int.castRingHom F)).comp (X^2) =
      (X^(P.natDegree%2)*a')^2+(X^((P.natDegree+1)%2)*b')^2 := by
    rw [hs,hpw,hpw]
    change (X^(P.natDegree%2))^2*a'^2-(-1)*(X^((P.natDegree+1)%2))^2*b'^2 = _
    ring
  let m := d+1
  have hpre : X^m*(P.map (Int.castRingHom F)).comp (X^2) =
      X^(a+b+c+e)*R^3*(R^2-C (short a+short b+short c+short e)) := by
    rw [show m = d+1 from rfl,pow_succ',mul_assoc,hFour,fourArm_identity]
  let M : F[X] := X^m * (X^(P.natDegree%2)*a')
  let N : F[X] := X^m * (X^((P.natDegree+1)%2)*b')
  have hsum : X^(m+(a+b+c+e))*R^3*(R^2-C (short a+short b+short c+short e)) = M^2+N^2 := by
    rw [pow_add,mul_assoc (X^m),mul_assoc (X^m),←hpre,hsq]
    change _ = (X^m*(X^(P.natDegree%2)*a'))^2+(X^m*(X^((P.natDegree+1)%2)*b'))^2
    ring
  obtain ⟨k,Q,hQ,ho⟩ := odd_at_one (m+(a+b+c+e)) (short a+short b+short c+short e)
  have he := congrArg (fun L : F[X] => L.comp T) hsum
  change _ = _ at he
  rw [ho,add_comp,pow_comp,pow_comp] at he
  exact no_odd_shift (M.comp T) (N.comp T) Q 1 hQ (by simp) (by simpa only [one_mul] using he)


/-- Before reduction, the terminal edge of the arm has squared weight ten,
and all subsequent steps have squared weight nine. -/
def path : ℕ → ℤ[X]
  | 0 => 1
  | 1 => X
  | 2 => X^2-10
  | k+3 => X * path (k+2) - 9 * path (k+1)

def matching (a b c d : ℕ) : ℤ[X] :=
  X*path (a+2)*path (b+2)*path (c+2)*path (d+2)
  - 10*(path (a+1)*path (b+2)*path (c+2)*path (d+2)
    + path (a+2)*path (b+1)*path (c+2)*path (d+2)
    + path (a+2)*path (b+2)*path (c+1)*path (d+2)
    + path (a+2)*path (b+2)*path (c+2)*path (d+1))

private theorem ten : (10:ℤ[X]).map (Int.castRingHom F) = 1 := by
  change (C (10:ℤ)).map (Int.castRingHom F) = 1
  rw [map_C,show (Int.castRingHom F) 10 = 1 by decide +kernel,map_one]

private theorem nine : (9:ℤ[X]).map (Int.castRingHom F) = 0 := by
  change (C (9:ℤ)).map (Int.castRingHom F) = 0
  rw [map_C,show (Int.castRingHom F) 9 = 0 by decide +kernel,map_zero]

theorem path_mod (k : ℕ) : (path k).map (Int.castRingHom F) = arm k := by
  induction k with
  | zero => simp [path,arm]
  | succ k ih =>
    match k with
    | 0 => simp [path,arm]
    | 1 => rw [path,arm,Polynomial.map_sub,Polynomial.map_pow,map_X,ten]
    | k+2 => rw [path,arm,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,
        map_X,ih,nine,zero_mul,sub_zero]

theorem matching_mod (a b c d : ℕ) :
    (matching a b c d).map (Int.castRingHom F) = fourArm a b c d := by
  simp only [matching,fourArm,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,
    map_X,ten,path_mod,one_mul]
  ring

open D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation

/-- The two polynomial identities are the matching expansion of the scaled
spectrum and its reduction by the zero eigenvalue factor. -/
theorem irrational_four_arms {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ht : G.IsAcyclic) (h : (diminishedSomborMatrix G).IsHermitian)
    (i j : Fin n) (he : G.Adj i j) (hi : G.degree i = 4) (hj : G.degree j = 2)
    (a b c e : ℕ) (P : ℤ[X]) (d : ℕ) (hp : P.Monic) (h0 : P.coeff 0 ≠ 0)
    (hm : (X:ℤ[X])^d * P.comp (X^2) = matching a b c e)
    (hc : (∏ v, (X - C (((6:ℕ):ℝ) / Real.sqrt 2 * h.eigenvalues v))) =
      (matching a b c e).map (algebraMap ℤ ℝ)) :
    Irrational (diminishedSomborEnergy G) := by
  by_contra hen
  have hw : 6^2 * (G.degree i ^ 2 + G.degree j ^ 2) =
      2 * (G.degree i + G.degree j)^2 * 10 := by rw [hi,hj]; norm_num
  have hf := ForestTransfer.norm_form_div_sqrt G ht h hen 6 (by decide) i j he 10 hw P d hp h0
  have hr := congrArg (fun Q : ℤ[X] => Q.map (Int.castRingHom F)) hm
  simp only [Polynomial.map_mul,Polynomial.map_pow,map_X,Polynomial.map_comp,matching_mod] at hr
  apply fourArm_norm_impossible P d a b c e hr
  apply hf
  rw [hc,←hm,Polynomial.map_mul,Polynomial.map_pow,map_X,Polynomial.map_comp,
    Polynomial.map_pow,map_X]

#print axioms irrational_four_arms
end
end SpiderThree
