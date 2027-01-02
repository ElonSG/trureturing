import ForestTransfer
import Mathlib.RingTheory.Polynomial.Vieta

namespace ForestTransfer
open Polynomial Matrix
open D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation

variable {n : ℕ} {ι : Type} [Fintype ι]

theorem scaled_rational {D k : ℕ} (hD : 0 < D) (hk : Odd k) (s : ι → ℝ)
    (h : ∃ q : ℚ, (Finset.univ.val.map (fun i => s i/((D:ℝ)*Real.sqrt 2))).esymm k = (q:ℝ)) :
    ∃ q : ℚ, (Finset.univ.val.map s).esymm k = Real.sqrt 2 * (q:ℝ) := by
  classical
  obtain ⟨q,hq⟩ := h
  obtain ⟨r,hr⟩ := hk
  let c := (D:ℝ)*Real.sqrt 2
  have hc : c ≠ 0 := by unfold c;positivity
  have he : (Finset.univ.val.map s).esymm k = c^k * (q:ℝ) := by
    rw [← hq,Finset.esymm_map_val, Finset.esymm_map_val,Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro t ht
    have hc' : (∏ _i ∈ t,c) = c^k := by rw [Finset.prod_const, (Finset.mem_powersetCard.mp ht).2]
    change (∏ i ∈ t,s i) = c^k * ∏ i ∈ t, s i / c
    rw [← hc',← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => by field_simp)
  refine ⟨(D:ℚ)^k * 2^r * q,?_⟩
  push_cast
  rw [he,show c=(D:ℝ)*Real.sqrt 2 from rfl,mul_pow,hr,
    pow_succ (Real.sqrt 2),pow_mul (Real.sqrt 2),Real.sq_sqrt (by norm_num)]
  ring

theorem even_odd_matching (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ht : G.IsAcyclic) (h : (diminishedSomborMatrix G).IsHermitian)
    (hen : ¬Irrational (diminishedSomborEnergy G))
    (s : ι → ℝ) (hs : ∀ i, 0 < s i) (P : ℤ[X]) (D : ℕ) (hD : 0 < D)
    (hmonic : P.Monic)
    (hf : P.map (algebraMap ℤ ℝ) = ∏ i, (X - C (s i^2)))
    (hmem : ∀ i, ∃ j, h.eigenvalues j = s i/((D:ℝ)*Real.sqrt 2))
    (k : ℕ) (hk : Odd k) (ha : k ≤ Fintype.card ι) :
    Even (P.coeff (Fintype.card ι-k)) := by
  classical
  have hi (i : ι) : IsIntegral ℤ (s i) := by
    refine ⟨P.comp (X^2), hmonic.comp (monic_X_pow _) (by simp),?_⟩
    rw [← Polynomial.eval_map,Polynomial.map_comp,Polynomial.map_pow,map_X,
      Polynomial.eval_comp,Polynomial.eval_pow,Polynomial.eval_X,hf,Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp
  obtain ⟨q,hq⟩ := scaled_rational hD hk s (transfer_subsets G ht h hen s hs P D hD k hf hmem)
  let z := P.coeff (Fintype.card ι-k)
  have coeff : ((Finset.univ.val.map fun i => (s i)^2).esymm k) = ((-z:ℤ):ℝ) := by
    have hcard : (Finset.univ.val.map (fun i => (s i)^2)).card = Fintype.card ι := by simp
    have hsub : Fintype.card ι - k ≤ (Finset.univ.val.map (fun i => (s i)^2)).card := by
      rw [hcard];omega
    have hcoef := Multiset.prod_X_sub_C_coeff _ hsub
    rw [hcard,Nat.sub_sub_self ha,hk.neg_one_pow,neg_one_mul] at hcoef
    have mathid : (Finset.univ.val.map (fun i => ((s i)^2:ℝ))).map (fun t => X - C t) =
        Finset.univ.val.map (fun i => X - C ((s i)^2)) := by rw [Multiset.map_map];rfl
    rw [mathid] at hcoef
    have hcast := congrArg (fun p : ℝ[X] => p.coeff (Fintype.card ι-k)) hf
    rw [coeff_map] at hcast
    change (algebraMap ℤ ℝ) z = (Finset.univ.val.map (fun i => X - C ((s i)^2))).prod.coeff
      (Fintype.card ι-k) at hcast
    rw [hcoef] at hcast
    simpa using (neg_eq_iff_eq_neg.mp hcast.symm)
  have hw := ForestParity.even_symmetric Finset.univ s (fun i _ => hi i)
    (r:=Real.sqrt 2) (Real.sq_sqrt (by norm_num)) k ⟨q,hq⟩ (-z) coeff
  simpa [z] using hw

#print axioms even_odd_matching
end ForestTransfer
