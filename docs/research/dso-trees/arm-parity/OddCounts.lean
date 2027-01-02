import BinaryPath

namespace BinaryPath
open Polynomial

theorem derivative_count (l : List ℕ) :
    derivative ((l.map L).prod) = 0 ↔ ∀ i, Even (l.count i) := by
  let s := l.toFinset
  let t := s.filter (fun i => Odd (l.count i))
  let b := ∏ i ∈ s, L i ^ (l.count i / 2)
  have h : (l.map L).prod = b^2 * ∏ i ∈ t, L i := by
    rw [Finset.prod_list_map_count]
    dsimp [b,t,s]
    rw [Finset.prod_filter,←Finset.prod_pow,←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : Odd (l.count i)
    · rw [ite_eq_left hi,←pow_mul,←pow_succ,show l.count i / 2 * 2 + 1 = l.count i by
        have := Nat.odd_iff.mp hi; omega]
    · rw [ite_eq_right hi,mul_one,←pow_mul,show l.count i / 2 * 2 = l.count i by
        have := Nat.not_odd_iff_even.mp hi
        have := Nat.even_iff.mp this
        omega]
  constructor
  · intro hg i
    by_contra hi
    have ht : i ∈ t := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
      (List.count_pos_iff.mp (by by_contra! hzero; simp [show l.count i=0 by omega] at hi)),
      Nat.not_even_iff_odd.mp hi⟩
    let u := t.sort (· ≤ ·)
    have hu : u ≠ [] := by
      intro he
      have hmem : i ∈ u := (Finset.mem_sort _).mpr ht
      rw [he] at hmem
      simp at hmem
    have hsort : u.Pairwise (· < ·) := by
      have h1 : u.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
      have h2 : u.Nodup := Finset.sort_nodup _ _
      apply List.pairwise_iff_get.mpr
      intro a b hab
      exact lt_of_le_of_ne (List.pairwise_iff_get.mp h1 a b hab) (List.pairwise_iff_get.mp h2 a b hab)
    have hprod : ∏ i ∈ t,L i = (u.map L).prod := by
      rw [← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
    have hder := derivative_nonzero u hu hsort
    have hb : b ≠ 0 := by
      intro hz
      have he := congrArg (eval (0:F)) hz
      simp [b,eval_prod,L_zero] at he
    rw [h,hprod,derivative_mul,derivative_sq,
        show C (2:F)=0 by rw [show (2:F)=0 by decide,map_zero]] at hg
    simp only [zero_mul,zero_add] at hg
    exact hder (eq_zero_of_ne_zero_of_mul_left_eq_zero (pow_ne_zero _ hb) hg)
  · intro he
    have ht : t = ∅ := by
      ext i
      simp [t, Nat.not_odd_iff_even.mpr (he i)]
    rw [h,ht,Finset.prod_empty,mul_one]
    rw [derivative_sq,show C (2:F)=0 by rw [show (2:F)=0 by decide,map_zero], zero_mul,zero_mul]

theorem square_path_product (l : List ℕ) :
    IsSquare ((l.map L).prod) ↔ ∀ i, Even (l.count i) := by
  constructor
  · rintro ⟨q,hq⟩
    apply (derivative_count l).mp
    rw [hq,←sq,derivative_sq,show C (2:F)=0 by rw [show (2:F)=0 by decide,map_zero],zero_mul,zero_mul]
  · intro h
    let b := ∏ i ∈ l.toFinset, L i ^ (l.count i / 2)
    refine ⟨b,?_⟩
    rw [Finset.prod_list_map_count,←sq]
    unfold b
    rw [←Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    rw [←pow_mul,show l.count i / 2 * 2 = l.count i by have := Nat.even_iff.mp (h i); omega]

end BinaryPath

#print axioms BinaryPath.square_path_product
