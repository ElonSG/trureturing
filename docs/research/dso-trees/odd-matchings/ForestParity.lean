import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

namespace ForestParity
variable {K : Type*} [Field K] [CharZero K]
open Finset

private theorem cast_int {x : K} (hx : IsIntegral ℤ x)
    (hq : ∃ q : ℚ, x = (q : K)) : ∃ z : ℤ, x = z := by
  obtain ⟨z,hz⟩ := hx.mem_range_ratCast_iff.mp
    (show x ∈ Set.range (fun q : ℚ => (q:K)) by
      obtain ⟨q,hq⟩ := hq
      exact ⟨q,hq.symm⟩)
  exact ⟨z,hz.symm⟩

/-- An algebraic integer whose quotient by a square root of two is rational
has square in twice the rational integers. -/
lemma twice_square {x r : K} (hx : IsIntegral ℤ x) (hr : r^2=2)
    (hq : ∃ q : ℚ, x=r*(q:K)) : ∃ z : ℤ, x^2=2*(z:K) := by
  obtain ⟨q,hq⟩ := hq
  have ri : IsIntegral ℤ r := IsIntegral.of_pow (by decide : 0 < 2)
    (by rw [hr]; simpa using (isIntegral_intCast (R:=ℤ) (B:=K) 2))
  obtain ⟨a,ha⟩ := cast_int (hx.mul ri) ⟨2*q, by
    rw [hq]
    push_cast
    linear_combination (q : K)*hr⟩
  obtain ⟨b,hb⟩ := cast_int (hx.mul hx) ⟨2*q^2,by
    rw [hq]
    push_cast
    have hw : ((q^2:ℚ):K)=(q:K)^2 := by rw [sq,sq,Rat.cast_mul]
    rw [hw]
    linear_combination (q:K)^2*hr⟩
  have h2 : a^2=2*b := by
    apply (Int.cast_injective (α:=K))
    push_cast
    rw [←ha, ←hb]
    linear_combination x^2*hr
  have he : Even a := (Int.even_pow.mp (show Even (a^2) by rw [h2]; exact even_two_mul _)).1
  obtain ⟨m,hm⟩ := he
  have hh : b=2*m^2 := by rw [hm] at h2; nlinarith
  exact ⟨m^2,by rw [sq,hb,hh];push_cast;rfl⟩

omit [CharZero K] in
private lemma correction {ι : Type*} (s : Finset ι) (f : ι → K)
    (h : ∀ i ∈ s, IsIntegral ℤ (f i)) :
    ∃ z : K, IsIntegral ℤ z ∧
    (∑ i ∈ s, f i)^2 = (∑ i ∈ s, (f i)^2) + 2*z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,isIntegral_zero,by simp⟩
  | @insert i s hi ih =>
    have hs := h i (Finset.mem_insert_self ..)
    have ht : ∀ j ∈ s, IsIntegral ℤ (f j) := fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨z,hz,hzz⟩ := ih ht
    exact ⟨z+f i*(∑ j ∈ s, f j),hz.add (hs.mul (IsIntegral.sum f ht)),by
      rw [Finset.sum_insert hi,Finset.sum_insert hi]
      linear_combination hzz⟩

theorem even_moment {ι : Type*} (s : Finset ι) (f : ι → K)
    (hf : ∀ i ∈ s, IsIntegral ℤ (f i)) {r : K} (hr : r^2=2)
    (hq : ∃ q : ℚ, (∑ i ∈ s, f i)=r*(q:K))
    (m : ℤ) (hm : (∑ i ∈ s, (f i)^2)=(m:K)) : Even m := by
  obtain ⟨z,hz⟩ := twice_square (IsIntegral.sum f hf) hr hq
  obtain ⟨w,hw,h⟩ := correction s f hf
  rw [hm,hz] at h
  have y : w=(((2*z-m : ℤ):ℚ)/2:ℚ) := by
    push_cast
    linear_combination -h/2
  obtain ⟨a,ha⟩ := cast_int hw ⟨_,y⟩
  rw [ha] at h
  refine ⟨z-a,?_⟩
  apply (Int.cast_injective (α:=K))
  push_cast
  linear_combination -h

/-- The odd-index square sums over all products in a fixed-cardinality
subfamily are even if the corresponding product sum divided by sqrt two
is rational and the square sum is an ordinary integer. -/
theorem even_symmetric {ι : Type*} (s : Finset ι) (f : ι → K)
    (hf : ∀ i ∈ s, IsIntegral ℤ (f i)) {r : K} (hr : r^2=2)
    (k : ℕ) (hq : ∃ q : ℚ, (s.val.map f).esymm k = r*(q:K))
    (m : ℤ) (hm : (s.val.map fun i => (f i)^2).esymm k=(m:K)) : Even m := by
  classical
  rw [Finset.esymm_map_val] at hq hm
  apply even_moment (s.powersetCard k) (fun t => ∏ i ∈ t, f i) ?_ hr hq m
  · simpa only [Finset.prod_pow] using hm
  · intro t ht
    exact IsIntegral.prod f (fun i hi => hf i ((mem_powersetCard.mp ht).1 hi))

#print axioms even_symmetric
end ForestParity
