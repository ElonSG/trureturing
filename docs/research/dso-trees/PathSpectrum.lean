import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace PathSpectrum


private lemma integer_of_rational_integral {x : ℝ}
    (hi : IsIntegral ℤ x) (hr : ∃ q : ℚ, x = (q:ℝ)) :
    ∃ z : ℤ, x = (z:ℝ) := by
  obtain ⟨q,rfl⟩ := hr
  have hq : IsIntegral ℤ q := IsIntegral.tower_bot (algebraMap ℚ ℝ).injective
    (by simpa using hi)
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
  rw [← hz]
  exact ⟨z,by simp⟩

theorem rational_multiple_sqrt_two {x : ℝ} (hi : IsIntegral ℤ x)
    (hr : ∃ q : ℚ, x = (q:ℝ) * Real.sqrt 2) :
    ∃ z : ℤ, x^2 = 2 * (z:ℝ)^2 := by
  obtain ⟨q,rfl⟩ := hr
  have ht : IsIntegral ℤ (Real.sqrt 2) :=
    IsIntegral.of_pow (by decide : 0 < 2) (by rw [Real.sq_sqrt (by norm_num)];simpa using
      (isIntegral_intCast (R:=ℤ) (B:=ℝ) 2))
  have hm : (q:ℝ)*Real.sqrt 2*Real.sqrt 2 = ((q*2:ℚ):ℝ) := by
    rw [mul_assoc,← pow_two,Real.sq_sqrt (by norm_num)]
    push_cast
    rfl
  obtain ⟨z,hz⟩ := integer_of_rational_integral (hi.mul ht) ⟨q*2,hm⟩
  have hcast : (q:ℝ)*2 = (z:ℝ) := by simpa using hm.symm.trans hz
  have hsq : IsIntegral ℤ ((z:ℝ)^2/2) := by
    convert hi.pow 2 using 1
    rw [← hcast,mul_pow,mul_pow,Real.sq_sqrt (by norm_num)]
    ring
  obtain ⟨a,ha⟩ := integer_of_rational_integral hsq ⟨(z:ℚ)^2/2,by push_cast;rfl⟩
  have he : z^2 = 2*a := by
    have hp : (z:ℝ)^2 = 2*(a:ℝ) := by linarith
    exact_mod_cast hp
  have hz2 : 2 ∣ z := by
    have h2 : 2 ∣ z*z := by rw [← pow_two,he];exact dvd_mul_right _ _
    exact (Int.prime_two.dvd_mul.mp h2).elim id id
  obtain ⟨u,hu⟩ := hz2
  rw [hu] at hcast
  push_cast at hcast
  refine ⟨u,?_⟩
  rw [mul_pow,Real.sq_sqrt (by norm_num),show (q:ℝ) = u by linarith, mul_comm]

private theorem twice_pairs {V : Type} (s : Finset V) (a : V → ℝ)
    (hi : ∀ i, IsIntegral ℤ (a i)) :
    ∃ b : ℝ, IsIntegral ℤ b ∧ (∑ i ∈ s, a i)^2 = ∑ i ∈ s, a i ^ 2 + 2*b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,isIntegral_zero,by simp⟩
  | @insert x s hh ih =>
    obtain ⟨b,hb,he⟩ := ih
    refine ⟨b+a x*(∑ i ∈ s,a i),hb.add ((hi x).mul (IsIntegral.sum a (fun i _ => hi i))),?_⟩
    rw [Finset.sum_insert hh,Finset.sum_insert hh,add_sq,he]
    ring

theorem odd_square_sum {V : Type} [Fintype V] (s : V → ℝ)
    (hi : ∀ i, IsIntegral ℤ (s i))
    (ho : ∃ m : ℕ, (∑ i, s i ^ 2) = (2:ℝ)*m+1) :
    Irrational ((2*∑ i,s i)/(3*Real.sqrt 2)) := by
  rintro ⟨q,hq⟩
  have hr : (∑ i,s i) = ((3*q/2:ℚ):ℝ)*Real.sqrt 2 := by
    have h := (div_eq_iff (by positivity : (3:ℝ)*Real.sqrt 2 ≠ 0)).mp hq.symm
    push_cast
    linarith
  obtain ⟨z,hz⟩ := rational_multiple_sqrt_two (IsIntegral.sum s (fun i _ => hi i)) ⟨_,hr⟩
  obtain ⟨b,hb,he⟩ := twice_pairs Finset.univ s hi
  obtain ⟨m,hm⟩ := ho
  obtain ⟨a,ha⟩ := integer_of_rational_integral hb ⟨(z:ℚ)^2 - m - 1/2, by push_cast;linarith⟩
  rw [ha,hm,hz] at he
  have bad : (2:ℤ)*z^2 = 2*(m:ℤ)+1+2*a := by exact_mod_cast he
  omega

#print axioms odd_square_sum
end PathSpectrum
