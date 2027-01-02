import Runs

namespace OddComb
open Polynomial

theorem pureDegree (n : ℕ) : (K n).natDegree = n := by
  have h := leading n
  apply natDegree_eq_of_le_of_coeff_ne_zero _ (by rw [h.1]; exact one_ne_zero)
  by_contra! he
  have hz := h.2 _ he
  exact (mt leadingCoeff_eq_zero.mp (by
    intro hf
    rw [hf,coeff_zero] at h
    exact zero_ne_one h.1)) hz

theorem normDegreeEven (a b : R) : Even (a^2+b^2).natDegree := by
  have sqDegree (c : R) : (c^2).natDegree=c.natDegree+c.natDegree := by
    by_cases hc : c=0
    · simp [hc]
    · rw [sq,natDegree_mul hc hc]
  rcases lt_trichotomy a.natDegree b.natDegree with h | h | h
  · rw [add_comm,natDegree_add_eq_left_of_natDegree_lt (by rw [sqDegree,sqDegree]; omega),sqDegree]
    exact ⟨_,rfl⟩
  · by_cases ha : a=0
    · rw [ha,zero_pow (by decide),zero_add,sqDegree]
      exact ⟨_,rfl⟩
    have hd : (a^2+b^2).natDegree=a.natDegree+a.natDegree := by
      apply natDegree_eq_of_le_of_coeff_ne_zero
      · apply natDegree_add_le_of_degree_le <;> rw [sqDegree] ; omega
      · rw [coeff_add,sq,sq,coeff_mul_degree_add_degree,h,coeff_mul_degree_add_degree]
        have hw : ∀ x y : F, x ≠ 0 → x*x+y*y ≠ 0 := by decide
        exact hw _ _ (mt leadingCoeff_eq_zero.mp ha)
    rw [hd]
    exact ⟨_,rfl⟩
  · rw [natDegree_add_eq_left_of_natDegree_lt (by rw [sqDegree,sqDegree]; omega),sqDegree]
    exact ⟨_,rfl⟩

/-- A special end contributes the cleared factor K_{l+1}+K_l in y=z-1. -/
noncomputable def oneEnd (l : ℕ) : R := K (l+1)+K l

theorem oneDegree (l : ℕ) : (oneEnd l).natDegree = l+1 := by
  rw [oneEnd,natDegree_add_eq_left_of_natDegree_lt]
  · rw [pureDegree]
  · rw [pureDegree,pureDegree]
    omega

theorem oneFormula (k : ℕ) : oneEnd (k+1) = (X+1)*K (k+1) - K k := by
  rw [oneEnd,K.eq_3 k]
  ring

theorem oneUnit (k : ℕ) : (oneEnd k).coeff 0 ≠ 0 := by
  have hk (i : ℕ) : (K (2*i)).coeff 0 ≠ 0 ∧ (K (2*i+1)).coeff 0 = 0 := by
    induction i with
    | zero => simp [K]
    | succ i ih =>
      rw [show 2*(i+1)=2*i+2 by omega,show 2*i+2+1=2*i+1+2 by omega,K,K]
      simp [ih]
  rw [oneEnd,coeff_add]
  rcases Nat.even_or_odd k with ⟨i,hi⟩ | ⟨i,hi⟩
  · rw [show k=2*i by omega,(hk i).2,zero_add]
    exact (hk i).1
  · rw [show k=2*i+1 by omega,show 2*i+1+1=2*(i+1) by omega,(hk i).2,add_zero]
    exact (hk (i+1)).1

theorem period (k : ℕ) : (K (k+3)).eval (-1) = (K k).eval (-1) := by
  rw [show k+3=k+1+2 by omega,K,K]
  simp

theorem specialZero (k : ℕ) : (oneEnd k).eval (-1) = 0 ↔ k%3=0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => norm_num [oneEnd,K]
    | 1 => norm_num [oneEnd,K]
    | 2 => norm_num [oneEnd,K]
    | k+3 =>
      rw [oneEnd,eval_add,show k+3+1=k+1+3 by omega,period,period,show (k+3)%3=k%3 by omega]
      simpa [oneEnd] using ih k (by omega)

theorem specialAtOne (k : ℕ) : (oneEnd k).eval 1 ≠ 0 := by
  have hx : ∀ i, (K (i+3)).eval 1 = -(K i).eval 1 := by
    intro i
    rw [show i+3=i+1+2 by omega,K,K]
    simp
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => norm_num [oneEnd,K]; decide
    | 1 => norm_num [oneEnd,K]
    | 2 => norm_num [oneEnd,K]
    | k+3 =>
      rw [oneEnd,eval_add,show k+3+1=k+1+3 by omega,hx,hx,←neg_add]
      exact neg_ne_zero.mpr (by simpa [oneEnd] using ih k (by omega))

/-- The two special ends can lie in one run only when the run is the entire path. -/
noncomputable def twoEnds (l : ℕ) : R := K (l+2)+2*K (l+1)+K l

theorem twoFormula (k : ℕ) :
    twoEnds (k+2) = (X+1)^2*K (k+2)-2*(X+1)*K (k+1)+K k := by
  rw [twoEnds,K.eq_3 (k+2),K.eq_3 (k+1),K.eq_3 k]
  ring

theorem twoDegree (l : ℕ) : (twoEnds l).natDegree = l+2 := by
  have h : (2*K (l+1):R).natDegree ≤ l+1 := by
    refine natDegree_mul_le.trans ?_
    rw [pureDegree]
    simp
  rw [twoEnds,natDegree_add_eq_left_of_natDegree_lt,natDegree_add_eq_left_of_natDegree_lt]
  · rw [pureDegree]
  · rw [pureDegree]; omega
  · rw [natDegree_add_eq_left_of_natDegree_lt]
    · rw [pureDegree,pureDegree]; omega
    · rw [pureDegree]; omega

theorem counting (m a b : ℕ) (hm : Odd m) (ha : Even (m+a))
    (hab : a%2=(1+b)%2) : Even b := by
  obtain ⟨k,hk⟩ := hm
  obtain ⟨j,hj⟩ := ha
  exact ⟨b/2, by omega⟩

end OddComb
#print axioms OddComb.twoFormula
#print axioms OddComb.specialZero
#print axioms OddComb.normDegreeEven
