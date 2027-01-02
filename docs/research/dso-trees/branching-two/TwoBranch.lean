import TwoLayer
import Mathlib

namespace BranchingTwo
open Polynomial

/-- Scaled matching weight with e edges, a touching a leaf, r uncovered
    trivalent skeleton vertices and z uncovered degree-two vertices. -/
def weight (e a r z l : ℕ) : ℤ :=
  (-5625)^e * 8^a * 250^r * 224^z * 1567^l

theorem term_mod (e a r z l : ℕ) (hl : a = 0 → Even l) (h : a = 0 → z = 0 → Even r) :
    (weight e a r z l : ZMod 8) =
      if a = 0 ∧ z = 0 ∧ r = 0 then (-1)^e
      else if a = 0 ∧ z = 0 ∧ r = 2 then 4 else 0 := by
  unfold weight
  push_cast
  rw [show (-5625:ZMod 8) = -1 by decide, show (250:ZMod 8) = 2 by decide,
    show (224:ZMod 8) = 0 by decide, show (1567:ZMod 8) = -1 by decide,
    show (8:ZMod 8) = 0 by decide]
  by_cases ha : a = 0
  · by_cases hz : z = 0
    · obtain ⟨t,ht⟩ := h ha hz
      obtain ⟨w,hw⟩  := hl ha
      rw [ha,hz,hw,←two_mul,pow_mul,show (-1:ZMod 8)^2=1 by decide,one_pow,
        ht,←two_mul,pow_mul,show (2:ZMod 8)^2=4 by decide]
      match t with
      | 0 => simp
      | 1 =>
        simp
        have hsmall : ∀ v : ZMod 8, (v = 1 ∨ v = -1) → v * 4 = 4 := by decide
        apply hsmall
        rcases Nat.even_or_odd e with he|he
        · exact Or.inl (he.neg_one_pow)
        · exact Or.inr (he.neg_one_pow)
      | t+2 =>
        rw [pow_add,show (4:ZMod 8)^2=0 by decide]
        simp
    · simp [hz]
  · simp [ha]

variable {I : Type} [DecidableEq I]

theorem total_mod (S : Finset I) (e a r z l : I → ℕ)
    (h : ∀ j ∈ S, (a j = 0 → Even (l j)) ∧ (a j = 0 → z j = 0 → Even (r j)))
    (perfect : I) (hp : perfect ∈ S)
    (huni : ∀ j ∈ S, (a j = 0 ∧ z j = 0 ∧ r j = 0) ↔ j = perfect)
    (hpair : Even (S.filter (fun j => a j = 0 ∧ z j = 0 ∧ r j = 2)).card) :
    (∑ j ∈ S, weight (e j) (a j) (r j) (z j) (l j) : ℤ) % 8 = 1 ∨
    (∑ j ∈ S, weight (e j) (a j) (r j) (z j) (l j) : ℤ) % 8 = 7 := by
  let T := S.filter (fun j => a j = 0 ∧ z j = 0 ∧ r j = 2)
  let c := ∑ j ∈ S, weight (e j) (a j) (r j) (z j) (l j)
  have hsum : (c:ZMod 8) = (-1)^(e perfect) + (T.card:ZMod 8)*4 := by
    unfold c
    rw [Int.cast_sum]
    calc
      _ = ∑ j ∈ S, ((if j = perfect then (-1:ZMod 8)^(e j) else 0) +
          if a j = 0 ∧ z j = 0 ∧ r j = 2 then (4:ZMod 8) else 0) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [term_mod _ _ _ _ _ (h j hj).1 (h j hj).2]
        by_cases he : j = perfect
        · have hh := (huni j hj).mpr he
          simp [←he,hh.1,hh.2.1,hh.2.2]
        · simp [he, (huni j hj)]
      _ = _ := by
        rw [Finset.sum_add_distrib]
        have hf : (∑ j ∈ S, if a j = 0 ∧ z j = 0 ∧ r j = 2 then (4:ZMod 8) else 0) = (T.card:ZMod 8)*4 := by
          unfold T
          rw [←Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [hf]
        simp [hp]
  obtain ⟨j,hj⟩ := hpair
  change T.card = j+j at hj
  rw [hj,Nat.cast_add,←two_mul] at hsum
  rw [mul_right_comm (2:ZMod 8),show (2:ZMod 8)*4 = 0 by decide,zero_mul,add_zero] at hsum
  rcases Nat.even_or_odd (e perfect) with he|he
  · rw [he.neg_one_pow] at hsum
    exact Or.inl ((ZMod.intCast_eq_intCast_iff' _ 1 8).mp hsum)
  · rw [he.neg_one_pow,show (-1:ZMod 8)=7 by decide] at hsum
    exact Or.inr ((ZMod.intCast_eq_intCast_iff' _ 7 8).mp hsum)

theorem exclusion {P : ℤ[X]} (hn : ∃ G H : ℤ[X], P = X^(P.natDegree%2) * G^2 - 2 * X^((P.natDegree+1)%2) * H^2) (s : ℤ) (hs : s ≠ 0)
    (l k q : ℕ) (hk : Even (l+k)) (hq : Odd q) (c : ℤ)
    (hc : c % 8 = 1 ∨ c % 8 = 7)
    (he : P.eval₂ (Int.castRingHom ℚ) (100*(s:ℚ)^2) =
      (100*(s:ℚ)^2)^P.natDegree *
      ((c:ℚ) / (2^(4*l+k)*125^(l+k))) * (9/10)^q) : False := by
  obtain ⟨G,H,hP⟩ := hn
  let u : ℚ := 10*s
  have hu : u ≠ 0 := by unfold u; positivity
  let g := G.eval₂ (Int.castRingHom ℚ) (100*(s:ℚ)^2)
  let h' := H.eval₂ (Int.castRingHom ℚ) (100*(s:ℚ)^2)
  have hval := congrArg (eval₂ (Int.castRingHom ℚ) (100*(s:ℚ)^2)) hP
  simp only [eval₂_sub,eval₂_mul,eval₂_pow,eval₂_X,eval₂_ofNat] at hval
  rw [he,show (100*(s:ℚ)^2)=u^2 by unfold u; ring] at hval
  apply no_value l k q hk hq c hc (u^(P.natDegree%2)*g/u^P.natDegree)
    (u^((P.natDegree+1)%2)*h'/u^P.natDegree)
  rw [div_pow,div_pow,←mul_div_assoc,←sub_div,div_eq_iff (pow_ne_zero _ (pow_ne_zero _ hu))]
  have hp (i : ℕ) : (u^i)^2=(u^2)^i := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  rw [mul_pow (u^(P.natDegree%2)) g, mul_pow (u^((P.natDegree+1)%2)) h',hp (P.natDegree%2),
    hp ((P.natDegree+1)%2),hp P.natDegree]
  unfold h' g
  rw [show u^2=100*(s:ℚ)^2 by unfold u; ring] at hval ⊢
  linear_combination -hval

end BranchingTwo
#print axioms BranchingTwo.total_mod
#print axioms BranchingTwo.exclusion
