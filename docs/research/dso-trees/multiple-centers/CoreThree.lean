import MixedLift
import Mathlib

open Polynomial
namespace CoreThree

variable {V I : Type} [Fintype V] [DecidableEq V]

private theorem pow_term_dvd (S T : Finset V) (T' : Finset I)
    (a : V → ℤ) (w : I → ℤ)
    (hwa : ∀ v ∈ S, (3 : ℤ) ∣ a v) (hww : ∀ e ∈ T', (9 : ℤ) ∣ w e)
    (hc : (S ∩ T).card ≤ T'.card) (hn : T'.Nonempty) :
    (3 : ℤ) ^ (S.card + 1) ∣
      (∏ v ∈ Finset.univ \ T, a v) * ∏ e ∈ T', w e := by
  have hs : (3 : ℤ) ^ (S \ T).card ∣ ∏ v ∈ Finset.univ \ T, a v := by
    rw [← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ (fun v hv => hwa v (Finset.mem_sdiff.mp hv).1)).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (fun v hv =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, (Finset.mem_sdiff.mp hv).2⟩))
  have he : (3 : ℤ) ^ (2 * T'.card) ∣ ∏ e ∈ T', w e := by
    rw [pow_mul, show (3 : ℤ) ^ 2 = 9 by norm_num, ← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ hww
  have hsum := Finset.card_sdiff_add_card_inter S T
  have ht := hn.card_pos
  exact (pow_dvd_pow _ (show S.card + 1 ≤ (S \ T).card + 2 * T'.card by omega)).trans
    (by rw [pow_add]; exact mul_dvd_mul hs he)

/-- The empty matching controls the 3-adic order when the marked vertices form
an independent set. A matching edge removes at most one marked factor. -/
theorem odd_order_sum (S : Finset V) (M : Finset (Finset I)) (ends : Finset I → Finset V)
    (a : V → ℤ) (w : I → ℤ) (hodd : Odd S.card)
    (hw : ∀ J ∈ M, ∀ e ∈ J, (9 : ℤ) ∣ w e)
    (hc : ∀ J ∈ M, (S ∩ ends J).card ≤ J.card)
    (hn : ∀ J ∈ M, J.Nonempty)
    (ha : ∀ v ∈ S, ∃ b : ℤ, a v = 3*b ∧ b%3 ≠ 0)
    (hu : ∀ v ∉ S, a v%3 ≠ 0) :
    ∃ k : ℕ, ∃ R : ℤ, (R%9 = 3 ∨ R%9 = 6) ∧
      (∏ v, a v) + (∑ J ∈ M, (∏ v ∈ Finset.univ \ ends J, a v) * ∏ e ∈ J,w e) = 9^k*R := by
  classical
  choose b hb hb' using ha
  let t : V → ℤ := fun v => if h : v ∈ S then b v h else a v
  have ht : ∀ v, t v % 3 ≠ 0 := by
    intro v
    dsimp [t]
    split_ifs with h
    · exact hb' v h
    · exact hu v h
  have hass : ∀ v, a v = (if v ∈ S then 3 else 1) * t v := by
    intro v
    by_cases hv : v ∈ S
    · simp [t, hv, hb v hv]
    · simp [t, hv]
  have hempty : (∏ v, a v) = 3 ^ S.card * ∏ v,t v := by
    simp_rw [hass, Finset.prod_mul_distrib]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one,
      Finset.filter_mem_eq_inter, Finset.univ_inter, mul_one]
  have hprod : (∏ v,t v)%3 ≠ 0 := by
    apply mt Int.dvd_iff_emod_eq_zero.mpr
    intro h
    let P3 : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    obtain ⟨v, _, hv⟩ := (P3.dvd_finsetProd_iff t).mp h
    exact ht v (Int.emod_eq_zero_of_dvd hv)
  let U := ∑ J ∈ M, (∏ v ∈ Finset.univ \ ends J, a v) * ∏ e ∈ J,w e
  have hU : (3 : ℤ) ^ (S.card + 1) ∣ U := by
    apply Finset.dvd_sum
    intro J hJ
    exact pow_term_dvd S (ends J) J a w
      (fun v hv => ⟨b v hv, hb v hv⟩) (hw J hJ) (hc J hJ) (hn J hJ)
  obtain ⟨d, hd⟩ := hU
  obtain ⟨k, hk⟩ := hodd
  let R := 3 * ((∏ v,t v) + 3*d)
  have hR : R % 9 = 3 ∨ R % 9 = 6 := by
    dsimp [R]
    omega
  have heq : (∏ v, a v) + U = 9^k*R := by
    rw [hempty, hd, hk, pow_succ, pow_succ, pow_succ, pow_mul, show (3:ℤ)^2 = 9 by norm_num]
    dsimp [R]
    ring
  exact ⟨k,R,hR,heq⟩

end CoreThree
