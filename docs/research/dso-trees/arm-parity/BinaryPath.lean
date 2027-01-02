import Mathlib

namespace BinaryPath
open Polynomial
abbrev F := ZMod 2
abbrev R := F[X]

noncomputable def M : ℕ → R
  | 0 => 1
  | 1 => 1
  | k+2 => M (k+1) + X * M k

theorem constant (k : ℕ) : (M k).eval 0 = 1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [M]
    | 1 => simp [M]
    | k+2 => simp [M,ih (k+1) (by omega)]

theorem two_zero : (2:R)=0 := by
  rw [show (2:R) = C (2:F) by rw [map_ofNat],show (2:F)=0 by decide,map_zero]

theorem double_zero (a : R) : a+a=0 := by rw [← two_mul,two_zero,zero_mul]

theorem even_odd (k : ℕ) : M (2*k+2) = M (k+1)^2 + X*M k^2 ∧
    M (2*k+3) = M (k+1)^2 := by
  induction k with
  | zero => constructor <;> simp [M]; linear_combination X * two_zero
  | succ k ih =>
    rw [show 2*(k+1)+2 = (2*k+2)+2 by omega,show 2*(k+1)+3 = (2*k+3)+2 by omega]
    rw [M, M.eq_3 (2*k+3), M.eq_3 k]
    rw [show 2*k+2+1=2*k+3 by omega,ih.1,ih.2]
    rw [show 2*k+3+1=2*k+2+2 by omega,M.eq_3 (2*k+2),
      show 2*k+2+1=2*k+3 by omega,ih.1,ih.2]
    constructor
    · linear_combination (-X*(M (k+1))*(M k)) * two_zero
    · linear_combination (X*M (k+1)^2-X*M (k+1)*M k) * two_zero

theorem cassini (k : ℕ) : M k*M (k+2) + M (k+1)^2 = X^(k+1) := by
  induction k with
  | zero => simp [M,add_assoc]; linear_combination two_zero
  | succ k ih =>
    rw [M.eq_3 (k+1),show k+1+1=k+2 by omega, M.eq_3 k,pow_succ]
    rw [M.eq_3 k] at ih
    linear_combination X*ih + (M (k+1)^2+X*M (k+1)*M k)*two_zero

noncomputable def L (k : ℕ) := M (2*k+2)
noncomputable def D (k : ℕ) := M k^2

theorem L_zero (k : ℕ) : (L k).eval 0 = 1 := constant _
theorem D_zero (k : ℕ) : (D k).eval 0 = 1 := by simp [D,constant]

theorem derivative_L (k : ℕ) : derivative (L k) = D k := by
  unfold L D
  rw [(even_odd k).1, derivative_add, derivative_mul, derivative_X,
      derivative_sq, derivative_sq, show C (2:F)=0 by rw [show (2:F)=0 by decide,map_zero]]
  simp

theorem adjacent (k : ℕ) :
    L k * D (k+1) + D k * L (k+1) = X^(2*k+2) := by
  unfold L D
  rw [(even_odd k).1,(even_odd (k+1)).1]
  rw [show 2*k+2 = (k+1)*2 by omega,pow_mul,←cassini]
  linear_combination (X*M k^2*M (k+1)^2-M k*M (k+2)*M (k+1)^2)*two_zero


private theorem eval_prod (l : List ℕ) : ((l.map L).prod).eval 0 = 1 := by
  induction l with
  | nil => simp
  | cons k l ih => simp [L_zero, ih]

private theorem telescoping (a d : ℕ) :
    ∃ U : R, U.eval 0 = (if d = 0 then 0 else 1) ∧
      D a*L (a+d) + L a*D (a+d) = X^(2*a+2)*U := by
  induction d with
  | zero =>
    refine ⟨0,by simp,?_⟩
    simp [mul_comm, double_zero]
  | succ d ih =>
    obtain ⟨U,hU,hu⟩ := ih
    let N := D a*L (a+d+1) + L a*D (a+d+1)
    have hp : N*L (a+d) =
        X^(2*a+2) * (U*L (a+d+1) + X^(2*d)*L a) := by
      have h := adjacent (a+d)
      rw [mul_add, ← mul_assoc (X^(2*a+2):R) (X^(2*d)), ← pow_add,show 2*a+2+2*d=2*(a+d)+2 by omega]
      unfold N
      linear_combination L (a+d+1)*hu + L a*h -
        (L a*D (a+d)*L (a+d+1))*two_zero
    have hD : X^(2*a+2) ∣ N :=
      (prime_X (R := F)).pow_dvd_of_dvd_mul_left (2*a+2) (by rw [X_dvd_iff,coeff_zero_eq_eval_zero,L_zero (a+d)]; simp)
        (by rw [mul_comm (L (a+d)) N, hp]; exact dvd_mul_right _ _)
    obtain ⟨b,hb⟩ := hD
    refine ⟨b, ?_, hb⟩
    rw [hb,mul_assoc] at hp
    have hc := mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) hp
    have hv := congrArg (eval (0:F)) hc
    simp only [eval_mul,eval_add,L_zero,eval_pow,eval_X,mul_one] at hv
    by_cases hd : d=0
    · subst d
      simp [hU] at hv
      exact hv
    · simp [hU,hd,zero_pow (show 2*d ≠ 0 by omega)] at hv
      exact hv

private theorem pair (a b : ℕ) (hab : a < b) :
    ∃ U : R, U.eval 0 = 1 ∧ D a*L b + L a*D b = X^(2*a+2)*U := by
  obtain ⟨U,hU,he⟩ := telescoping a (b-a)
  rw [show a+(b-a)=b by omega] at he
  exact ⟨U,by simpa [show b-a ≠ 0 by omega] using hU,he⟩

/-- For a strictly increasing list of even path orders, the product derivative
is nonzero. Pairing adjacent orders leaves a first nonzero term that no later
pair can cancel. -/
theorem derivative_nonzero (l : List ℕ) (hl : l ≠ [])
    (hs : l.Pairwise (· < ·)) : derivative ((l.map L).prod) ≠ 0 := by
  suffices h : ∀ l : List ℕ, l.Pairwise (· < ·) →
      (Odd l.length → (derivative ((l.map L).prod)).eval 0 = 1) ∧
      (∀ a ∈ l.head?, Even l.length →
        ∃ U : R, U.eval 0 = 1 ∧ derivative ((l.map L).prod) = X^(2*a+2)*U) by
    obtain ⟨hodd,heven⟩ := h l hs
    rcases Nat.even_or_odd l.length with he | ho
    · cases l with
      | nil => contradiction
      | cons a l =>
        obtain ⟨U,hU,hh⟩ := heven a (by simp) he
        rw [hh]
        exact mul_ne_zero (pow_ne_zero _ X_ne_zero) (by intro hz; simp [hz] at hU)
    · intro hz
      have h := hodd ho
      simp [hz] at h
  intro l
  induction l using List.twoStepInduction with
  | nil => simp
  | singleton a => simp [derivative_L,D_zero]
  | cons_cons a b l ih =>
    intro hs
    obtain ⟨ha, hb⟩ := List.pairwise_cons.mp hs
    obtain ⟨hb', hls⟩ := List.pairwise_cons.mp hb
    obtain ⟨hodd,heven⟩ := ih hls
    obtain ⟨U,hU,hu⟩ := pair a b (ha b (by simp))
    let T := (l.map L).prod
    have hcalc : derivative (((a::b::l).map L).prod) =
        X^(2*a+2)*U*T + L a*L b*derivative T := by
      simp only [List.map_cons,List.prod_cons,derivative_mul,derivative_L]
      linear_combination T*hu
    have hT := eval_prod l
    constructor
    · intro ho
      rw [hcalc]
      simp only [eval_add,eval_mul,eval_pow,eval_X,L_zero,zero_pow (by omega : 2*a+2 ≠ 0),
        zero_mul,one_mul,zero_add]
      exact hodd (by have := Nat.odd_iff.mp ho; apply Nat.odd_iff.mpr; simp at this; omega)
    · intro c hc he
      have hc' : c = a := by simpa using (show a = c from by simpa using hc).symm
      subst c
      have hle : Even l.length := by
        have := Nat.even_iff.mp he
        apply Nat.even_iff.mpr
        simp at this
        omega
      cases l with
      | nil =>
        refine ⟨U,hU,?_⟩
        rw [hcalc]
        simp [T]
      | cons d l =>
        obtain ⟨W,hW,hw⟩ := heven d (by simp) hle
        have had : a < d := ha d (by simp)
        have hgap : 2*a+2 < 2*d+2 := by omega
        refine ⟨U*T + X^(2*d+2-(2*a+2))*L a*L b*W, ?_, ?_⟩
        · simp [hU,show T.eval 0 = 1 from hT,hW,L_zero,zero_pow (show 2*d-2*a ≠ 0 by omega)]
        · rw [hcalc,hw,mul_add]
          rw [show X^(2*d+2) = (X:R)^(2*a+2)*X^(2*d+2-(2*a+2)) by rw [←pow_add]; congr 1; omega]
          ring

theorem distinct_even_paths_not_square (l : List ℕ) (hl : l ≠ [])
    (hs : l.Pairwise (· < ·)) : ¬ IsSquare ((l.map L).prod) := by
  rintro ⟨Q,hQ⟩
  have h := derivative_nonzero l hl hs
  rw [hQ,← sq,derivative_sq,show C (2:F)=0 by rw [show (2:F)=0 by decide,map_zero],
    zero_mul,zero_mul] at h
  exact h rfl

end BinaryPath

#print axioms BinaryPath.distinct_even_paths_not_square
