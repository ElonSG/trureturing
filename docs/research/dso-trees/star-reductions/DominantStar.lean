import SpiderNorm
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

namespace DominantStar
open Polynomial
open D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation

variable {p : ℕ} [Fact p.Prime]

/-- For a nonsquare u, the form a² - u b² is anisotropic. -/
private theorem anisotropic {u a b : ZMod p} (hu : ¬ IsSquare u)
    (h : a^2-u*b^2 = 0) : a=0 ∧ b=0 := by
  by_cases hb : b = 0
  · rw [hb,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at h
    exact ⟨eq_zero_of_pow_eq_zero h,hb⟩
  · exfalso
    apply hu
    refine (isSquare_iff_exists_sq u).mpr ⟨a/b,?_⟩
    rw [div_pow,eq_div_iff (pow_ne_zero _ hb)]
    exact (sub_eq_zero.mp h).symm

/-- A nonsquare unit at the origin rules out odd order of vanishing. -/
private theorem order_obstruction (A B U Q : (ZMod p)[X]) {k : ℕ}
    (hu : ¬ IsSquare (U.coeff 0)) (hq : Q.coeff 0 ≠ 0)
    (he : X^(2*k+1)*Q = A^2-U*B^2) : False := by
  induction k generalizing A B with
  | zero =>
    have h0 := congrArg (fun f : (ZMod p)[X] => f.coeff 0) he
    simp [sq] at h0
    obtain ⟨ha,hb⟩ := anisotropic hu (by simpa [sq] using h0.symm)
    obtain ⟨A',hA⟩ := X_dvd_iff.mpr ha
    obtain ⟨B',hB⟩ := X_dvd_iff.mpr hb
    rw [hA,hB,Nat.mul_zero,zero_add,pow_one] at he
    have h : X*Q = X*(X*(A'^2-U*B'^2)) := by rw [he]; ring
    exact hq (X_dvd_iff.mp ⟨_,mul_left_cancel₀ (by simp) h⟩)
  | succ k ih =>
    have h0 := congrArg (fun f : (ZMod p)[X] => f.coeff 0) he
    have hp : (X^(2*(k+1)+1):(ZMod p)[X]).coeff 0 = 0 := by
      rw [coeff_zero_eq_eval_zero,eval_pow,eval_X,zero_pow (by omega)]
    simp only [mul_coeff_zero,hp,zero_mul,coeff_sub,sq] at h0
    obtain ⟨ha,hb⟩ := anisotropic hu (by simpa [sq] using h0.symm)
    obtain ⟨A',hA⟩ := X_dvd_iff.mpr ha
    obtain ⟨B',hB⟩ := X_dvd_iff.mpr hb
    rw [hA,hB] at he
    have h : X^2*(X^(2*k+1)*Q) = X^2*(A'^2-U*B'^2) := by
      rw [←mul_assoc,←pow_add,show 2+(2*k+1)=2*(k+1)+1 by omega,he]
      ring
    exact ih A' B' (mul_left_cancel₀ (pow_ne_zero _ (by simp)) h)

private theorem norm_odd_order (P : ℤ[X]) (r k : ℕ) (w : ZMod p) (Q : (ZMod p)[X])
    (hw : ¬ IsSquare (2*w)) (hq : Q.eval w ≠ 0)
    (he : X^r*P.map (Int.castRingHom (ZMod p)) = (X-C w)^(2*k+1)*Q) :
    ¬ ∃ A B : ℤ[X], P = X^(P.natDegree%2)*A^2 - 2*X^((P.natDegree+1)%2)*B^2 := by
  rintro ⟨A,B,h⟩
  let T : (ZMod p)[X] := X+C w
  let a := (A.map (Int.castRingHom (ZMod p))).comp T
  let b := (B.map (Int.castRingHom (ZMod p))).comp T
  have hn : w ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hw
    exact hw ⟨0,by simp⟩
  have hh := congrArg (fun f : (ZMod p)[X] => f.comp T) he
  have hm := congrArg (fun f : ℤ[X] => (f.map (Int.castRingHom (ZMod p))).comp T) h
  simp only [mul_comp,pow_comp,sub_comp,X_comp,C_comp,show T-C w = X by unfold T; ring] at hh
  simp only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,map_X,
    sub_comp,mul_comp,pow_comp,X_comp,Polynomial.map_ofNat,
    show (2:(ZMod p)[X]).comp T = 2 from C_comp] at hm
  rw [hm] at hh
  change T^r*(T^(P.natDegree%2)*a^2-2*T^((P.natDegree+1)%2)*b^2) =
    X^(2*k+1)*Q.comp T at hh
  let R := T^r*Q.comp T
  have hR : R.coeff 0 ≠ 0 := by
    simp only [R,T,coeff_zero_eq_eval_zero,eval_mul,eval_pow,eval_add,eval_X,eval_C,
      zero_add,eval_comp]
    exact mul_ne_zero (pow_ne_zero _ hn) hq
  have hU : ¬ IsSquare ((2*T).coeff 0) := by
    simpa [T,coeff_zero_eq_eval_zero] using hw
  rcases Nat.even_or_odd P.natDegree with hc | hc
  · have hc := Nat.even_iff.mp hc
    rw [hc,show (P.natDegree+1)%2 = 1 by omega] at hh
    apply order_obstruction (T^r*a) (T^r*b) (2*T) R hU hR (k:=k)
    unfold R
    linear_combination -T^r*hh
  · have hc := Nat.odd_iff.mp hc
    rw [hc,show (P.natDegree+1)%2 = 0 by omega] at hh
    have hU' : ¬ IsSquare ((2*T).coeff 0) := hU
    apply order_obstruction (T^r*T*a) (T^r*b) (2*T) (T*R) hU'
      (by rw [mul_coeff_zero]; exact mul_ne_zero (by simpa [T] using hn) hR) (k:=k)
    unfold R
    linear_combination -T*T^r*hh

/-- A scaled forest spectrum reducing to a single nonzero squared root
of odd multiplicity, or several such roots with the others distinct from w. -/
theorem irrational_of_odd_root {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ht : G.IsAcyclic) (h : (diminishedSomborMatrix G).IsHermitian)
    (D : ℕ) (hD : 0 < D) (i j : Fin n) (he : G.Adj i j) (q : ℕ)
    (hw : D ^ 2 * (G.degree i ^ 2 + G.degree j ^ 2) =
      2 * (G.degree i + G.degree j) ^ 2 * q)
    (P : ℤ[X]) (d : ℕ) (hp : P.Monic) (h0 : P.coeff 0 ≠ 0)
    (hc : (∏ v, (X - C ((D:ℝ) / Real.sqrt 2 * h.eigenvalues v))) =
      (X:ℝ[X])^d * (P.map (algebraMap ℤ ℝ)).comp (X^2))
    (r k : ℕ) (w : ZMod p) (Q : (ZMod p)[X])
    (hn : ¬ IsSquare (2*w)) (hq : Q.eval w ≠ 0)
    (hr : X^r*P.map (Int.castRingHom (ZMod p)) = (X-C w)^(2*k+1)*Q) :
    Irrational (diminishedSomborEnergy G) := by
  by_contra hen
  exact norm_odd_order P r k w Q hn hq hr
    (ForestTransfer.norm_form_div_sqrt G ht h hen D hD i j he q hw P d hp h0 hc)

/-- For primes congruent to three modulo four the center of degree -2
modulo p gives a nonsquare at the dominant squared root. -/
theorem center_obstruction (hp : p % 4 = 3) (hp3 : 3 < p)
    (d : ℕ) (hd : p ∣ d+2) : ¬ IsSquare (2*(18*((d:ZMod p)^2+4)*d)) := by
  have hz : (d:ZMod p) = -2 := by
    have h := (ZMod.natCast_eq_zero_iff (d+2) p).mpr hd
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  rw [hz,show (2*(18*((-2:ZMod p)^2+4)*(-2))) = -1*24^2 by ring]
  intro hs
  have h24 : (24:ZMod p) ≠ 0 := by
    have h2 : (2:ZMod p) ≠ 0 := by
      exact_mod_cast mt (ZMod.natCast_eq_zero_iff 2 p).mp (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    have h3 : (3:ZMod p) ≠ 0 := by
      exact_mod_cast mt (ZMod.natCast_eq_zero_iff 3 p).mp (Nat.not_dvd_of_pos_of_lt (by decide) hp3)
    rw [show (24:ZMod p) = 2^3*3 by ring]
    exact mul_ne_zero (pow_ne_zero _ h2) h3
  have hs' := hs.mul ((isSquare_iff_exists_sq ((24:ZMod p)^2)).mpr ⟨24,rfl⟩).inv
  rw [mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ h24),mul_one] at hs'
  exact ZMod.exists_sq_eq_neg_one_iff.mp hs' hp


/-- A single star in the reduced spectrum, expressed in the unreduced
variable. The zero factors have no effect because w is nonzero. -/
theorem irrational_of_star {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ht : G.IsAcyclic) (h : (diminishedSomborMatrix G).IsHermitian)
    (D : ℕ) (hD : 0 < D) (i j : Fin n) (he : G.Adj i j) (q : ℕ)
    (hw : D ^ 2 * (G.degree i ^ 2 + G.degree j ^ 2) =
      2 * (G.degree i + G.degree j) ^ 2 * q)
    (P : ℤ[X]) (d : ℕ) (hp : P.Monic) (h0 : P.coeff 0 ≠ 0)
    (hc : (∏ v, (X - C ((D:ℝ) / Real.sqrt 2 * h.eigenvalues v))) =
      (X:ℝ[X])^d * (P.map (algebraMap ℤ ℝ)).comp (X^2))
    (u : ℕ) (w : ZMod p) (hn : ¬ IsSquare (2*w))
    (hpar : Even (u+d))
    (hr : (X:(ZMod p)[X])^d * (P.map (Int.castRingHom (ZMod p))).comp (X^2) =
      X^u * (X^2-C w)) :
    Irrational (diminishedSomborEnergy G) := by
  obtain ⟨s,hs⟩ := hpar
  have hn' : w ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hn
    exact hn ⟨0,by simp⟩
  apply irrational_of_odd_root G ht h D hD i j he q hw P d hp h0 hc d 0 w (X^s) hn
    (by rw [eval_pow,eval_X]; exact pow_ne_zero _ hn')
  apply expand_injective (by decide : 0 < 2)
  simp only [map_mul,map_pow,map_sub,expand_eq_comp_X_pow,X_comp,C_comp]
  rw [←pow_mul,←pow_mul,show 2*s=u+d by omega,show 2*d=d+d by omega,
    pow_add _ d d,pow_add _ u d,mul_assoc,hr]
  ring


private theorem prime_factor_three (n : ℕ) (h : n % 4 = 3) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hd : p ∣ n := Nat.minFac_dvd n
    by_cases h3 : p % 4 = 3
    · exact ⟨p,hp,h3,hd⟩
    have h1 : p % 4 = 1 := by
      rcases hp.eq_two_or_odd with he | he
      · obtain ⟨m,hm⟩ := hd
        rw [he] at hm
        omega
      · omega
    have hm := Nat.mul_div_cancel' hd
    have hq : (n/p)%4 = 3 := by
      rw [← hm,Nat.mul_mod,h1,one_mul,Nat.mod_mod] at h
      exact h
    obtain ⟨q,hq',h3',hd'⟩ := ih _ (Nat.div_lt_self (by omega) hp.one_lt) hq
    exact ⟨q,hq',h3',Nat.dvd_trans hd' ⟨p,by rw [Nat.mul_comm,hm]⟩⟩

/-- The exceptional ternary case for an odd center of degree three modulo four
always has another prime divisor of its center denominator. -/
theorem extra_prime (d : ℕ) (hd : d%4 = 3) (h3 : 3 ∣ d+2) (h9 : ¬9 ∣ d+2) :
    ∃ p : ℕ, p.Prime ∧ 3<p ∧ p%4=3 ∧ p ∣ d+2 := by
  obtain ⟨n,hn⟩ := h3
  obtain ⟨p,hp,h4,hpn⟩ := prime_factor_three n (by omega)
  have hp3 : 3 < p := by
    by_contra h
    have he : p=3 := by omega
    rw [he] at hpn
    obtain ⟨m,hm⟩ := hpn
    exact h9 ⟨m,by omega⟩
  exact ⟨p,hp,hp3,h4,by obtain ⟨m,hm⟩ := hpn; exact ⟨3*m,by rw [hn,hm]; ring⟩⟩

#print axioms irrational_of_odd_root
#print axioms center_obstruction
#print axioms irrational_of_star
#print axioms extra_prime
end DominantStar
