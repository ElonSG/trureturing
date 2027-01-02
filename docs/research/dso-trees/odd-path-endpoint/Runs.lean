import Mathlib

namespace OddComb
open Polynomial

abbrev F := ZMod 3
abbrev R := F[X]

noncomputable def K : ℕ → R
  | 0 => 1
  | 1 => X
  | k+2 => X*K (k+1)-K k

theorem coefficients (n i : ℕ) (h : (K n).coeff i ≠ 0) : i%2=n%2 := by
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    match n with
    | 0 => simp [K,coeff_one] at h; omega
    | 1 => simp [K,coeff_X] at h; omega
    | n+2 =>
      rw [K,coeff_sub] at h
      by_cases he : (K n).coeff i = 0
      · rw [he,sub_zero] at h
        cases i with
        | zero => simp at h
        | succ i =>
          rw [coeff_X_mul] at h
          have := ih (n+1) (by omega) i h
          omega
      · have := ih n (by omega) i he
        omega

theorem leading (n : ℕ) : (K n).coeff n=1 ∧ ∀ i, n < i → (K n).coeff i=0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [K,coeff_one]; omega
    | 1 => simp [K,coeff_X]; omega
    | n+2 =>
      obtain ⟨a,b⟩ := ih (n+1) (by omega)
      obtain ⟨_,d⟩ := ih n (by omega)
      rw [K]
      constructor
      · rw [coeff_sub,coeff_X_mul,a,d _ (by omega),sub_zero]
      · rintro (_|i) h
        · omega
        · rw [coeff_sub,coeff_X_mul,b i (by omega),d _ (by omega),sub_zero]

theorem order (n : ℕ) : (K n).natTrailingDegree%2=n%2 := by
  have hn : K n ≠ 0 := by
    intro h
    have he := (leading n).1
    rw [h,coeff_zero] at he
    exact zero_ne_one he
  exact coefficients _ _ (coeff_natTrailingDegree_ne_zero.mpr hn)

theorem parity (l : List ℕ) (h : (l.map K).prod ≠ 0) :
    ((l.map K).prod).natTrailingDegree%2=l.sum%2 := by
  induction l with
  | nil => simp
  | cons n l ih =>
    rw [List.map_cons,List.prod_cons] at h ⊢
    rw [natTrailingDegree_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h),
      List.sum_cons]
    have h₁ := order n
    have h₂ := ih (right_ne_zero_of_mul h)
    omega

private theorem squares (a b : F) (h : a ≠ 0 ∨ b ≠ 0) : a^2+b^2 ≠ 0 := by
  revert a b
  decide

theorem normEven (a b : R) : Even (a^2+b^2).natTrailingDegree := by
  by_cases ha : a = 0
  · rw [ha,zero_pow (by decide),zero_add]
    by_cases hb : b = 0
    · simp [hb]
    rw [sq,natTrailingDegree_mul hb hb]
    exact ⟨_, rfl⟩
  by_cases hb : b = 0
  · rw [hb,zero_pow (by decide),add_zero,sq,natTrailingDegree_mul ha ha]
    exact ⟨_, rfl⟩
  let d := min a.natTrailingDegree b.natTrailingDegree
  have aux (f : R) (hf : f ≠ 0) (hd : d ≤ f.natTrailingDegree) :
      (f^2).coeff (d+d) = f.coeff d ^2 ∧ ∀ i, i<d+d → (f^2).coeff i=0 := by
    rw [sq,sq]
    have h := natTrailingDegree_mul hf hf
    constructor
    · rcases hd.eq_or_lt with he|he
      · rw [he,coeff_mul_natTrailingDegree_add_natTrailingDegree]; rfl
      · rw [coeff_eq_zero_of_lt_natTrailingDegree (by omega),
          coeff_eq_zero_of_lt_natTrailingDegree (by omega),mul_zero]
    · intro i hi
      exact coeff_eq_zero_of_lt_natTrailingDegree (by omega)
  obtain ⟨h₁,h₂⟩ := aux a ha (min_le_left _ _)
  obtain ⟨h₃,h₄⟩ := aux b hb (min_le_right _ _)
  have e : (a^2+b^2).coeff (d+d) ≠ 0 := by
    rw [coeff_add,h₁,h₃]
    apply squares
    rcases le_total a.natTrailingDegree b.natTrailingDegree with h|h
    · left
      rw [show d=a.natTrailingDegree from min_eq_left h]
      exact coeff_natTrailingDegree_ne_zero.mpr ha
    · right
      rw [show d=b.natTrailingDegree from min_eq_right h]
      exact coeff_natTrailingDegree_ne_zero.mpr hb
  have hle := natTrailingDegree_le_of_ne_zero e
  have hge : d+d ≤ (a^2+b^2).natTrailingDegree := by
    by_contra! hlt
    have he : a^2+b^2 ≠ 0 := by intro h; rw [h,coeff_zero] at e; exact e rfl
    have hw := coeff_natTrailingDegree_ne_zero.mpr he
    rw [coeff_add,h₂ _ hlt,h₄ _ hlt,add_zero] at hw
    exact hw rfl
  rw [le_antisymm hle hge]
  exact ⟨_, rfl⟩

theorem obstruction (l : List ℕ) (h : Odd l.sum) (g u v : R)
    (hg : g.coeff 0 ≠ 0) (he : g*(l.map K).prod = u^2+v^2) : False := by
  have hp : ∀ s : List ℕ, (s.map K).prod ≠ 0 := by
    intro l
    induction l with
    | nil => simp
    | cons n l ih =>
      rw [List.map_cons,List.prod_cons]
      apply mul_ne_zero
      · intro hz
        have hx := (leading n).1
        rw [hz,coeff_zero] at hx
        exact zero_ne_one hx
      · apply ih
  specialize hp l
  have hn := normEven u v
  rw [←he,natTrailingDegree_mul (by intro hz; rw [hz,coeff_zero] at hg; exact hg rfl) hp,
    natTrailingDegree_eq_zero.mpr (Or.inr hg),zero_add] at hn
  have hx := parity l hp
  rw [Nat.even_iff] at hn
  obtain ⟨k,hk⟩ := h
  omega

end OddComb
#print axioms OddComb.obstruction
