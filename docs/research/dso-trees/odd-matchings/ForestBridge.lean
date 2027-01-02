import ForestCoeffs
import Mathlib.Analysis.Complex.Polynomial.Basic

open Polynomial Matrix
open D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation

namespace ForestTransfer

variable {n : ℕ}

lemma spectral_lift (P : ℤ[X]) (hp : P.Monic) (h0 : P.coeff 0 ≠ 0)
    (a : Fin n → ℝ) (d : ℕ)
    (hc : (∏ i, (X - C (a i))) = (X:ℝ[X])^d * (P.map (algebraMap ℤ ℝ)).comp (X^2)) :
    ∃ s : Fin P.natDegree → ℝ, (∀ i, 0 < s i) ∧
      P.map (algebraMap ℤ ℝ) = ∏ i, (X-C (s i^2)) ∧
      ∀ i, ∃ j, a j = s i := by
  let T := (P.map (algebraMap ℤ ℝ)).map Complex.ofRealHom
  have ht : T.Monic := (hp.map _).map _
  have heval (z : ℂ) (h : T.eval (z^2)=0) : ∃ i, (a i:ℂ) = z := by
    have hmap := congrArg (Polynomial.map Complex.ofRealHom) hc
    simp only [Polynomial.map_prod, Polynomial.map_sub,map_X,map_C,Polynomial.map_mul,
      Polynomial.map_pow,Polynomial.map_comp] at hmap
    have hzero := congrArg (Polynomial.eval z) hmap
    simp only [eval_prod,eval_sub,eval_X,eval_C,eval_mul,eval_pow,eval_comp] at hzero
    rw [show ((P.map (algebraMap ℤ ℝ)).map Complex.ofRealHom) = T from rfl,
      h,mul_zero,Finset.prod_eq_zero_iff] at hzero
    obtain ⟨i,_,hi⟩ := hzero
    exact ⟨i,(sub_eq_zero.mp hi).symm⟩
  have hroot (x : ℂ) (hx : x ∈ T.roots) : ∃ t : ℝ, 0 < t ∧ x=(t:ℂ)^2 ∧ ∃ i, a i = t := by
    have hzero := (mem_roots ht.ne_zero).mp hx
    have hnx : x ≠ 0 := by
      intro ez
      have hz : T.eval x = 0 := hzero
      rw [ez,←coeff_zero_eq_eval_zero] at hz
      simp [T,coeff_map,h0] at hz
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq x (by decide : 0<2)
    obtain ⟨i,hi⟩ := heval z (by rw [hz];exact hzero)
    have hai : a i ≠ 0 := by
      intro hz0
      apply hnx
      rw [←hz,←hi,hz0]
      simp
    have he : x = ((|a i|:ℝ):ℂ)^2 := by
      rw [←Complex.ofReal_pow,sq_abs,Complex.ofReal_pow,hi,hz]
    obtain ⟨j,hj⟩ := heval ((|a i|:ℝ):ℂ) (by rw [←he];exact hzero)
    exact ⟨_,abs_pos.mpr hai,he,j,Complex.ofReal_injective hj⟩
  let L := T.roots.toList
  have hcL : L.length=P.natDegree := by
    simp only [L,Multiset.length_toList,← (IsAlgClosed.splits T).natDegree_eq_card_roots]
    simpa only [T] using ((hp.map (algebraMap ℤ ℝ)).natDegree_map Complex.ofRealHom).trans
      (hp.natDegree_map _)
  have hl (i : Fin L.length) : ∃ t : ℝ, 0 < t ∧ L.get i=(t:ℂ)^2 ∧ ∃ j, a j=t :=
    hroot _ (Multiset.mem_toList.mp (L.get_mem i))
  choose s hs using hl
  suffices hp' : P.map (algebraMap ℤ ℝ) = ∏ i, (X-C (s i^2)) by
    rw [←hcL]
    exact ⟨s,fun i => (hs i).1,hp',fun i => (hs i).2.2⟩
  apply Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
  rw [Polynomial.map_prod,show (P.map (algebraMap ℤ ℝ)).map Complex.ofRealHom = T from rfl]
  rw [(IsAlgClosed.splits T).eq_prod_roots_of_monic ht]
  have hr : T.roots = (List.ofFn L.get : List ℂ) := by
    rw [List.ofFn_get]
    exact (Multiset.coe_toList _).symm
  rw [hr, Multiset.map_coe,Multiset.prod_coe, ←List.ofFn_comp', List.prod_ofFn]
  refine Finset.prod_congr rfl ?_
  intro i hi
  change X - C (L.get i) = Polynomial.map Complex.ofRealHom (X - C (s i ^ 2))
  rw [(hs i).2.1,Polynomial.map_sub,map_X,map_C,map_pow]
  rw [map_pow Complex.ofRealHom, map_pow C]
  rfl


/-- The hypothesis hc is the scaled characteristic identity. It can be
verified for a particular instance without exhibiting any eigenvalues. -/
theorem irrational_of_odd_coeff (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ht : G.IsAcyclic) (h : (diminishedSomborMatrix G).IsHermitian)
    (D : ℕ) (hD : 0 < D) (P : ℤ[X]) (d : ℕ) (hp : P.Monic) (h0 : P.coeff 0 ≠ 0)
    (hc : (∏ i, (X - C ((D:ℝ) * Real.sqrt 2 * h.eigenvalues i))) =
      (X:ℝ[X])^d * (P.map (algebraMap ℤ ℝ)).comp (X^2))
    (k : ℕ) (hk : Odd k) (ha : k ≤ P.natDegree)
    (hs : ¬ Even (P.coeff (P.natDegree-k))) : Irrational (diminishedSomborEnergy G) := by
  by_contra hr
  obtain ⟨s,hpos,hfactor,hm⟩ :=
    spectral_lift P hp h0 (fun i => (D:ℝ) * Real.sqrt 2 * h.eigenvalues i) d hc
  apply hs
  have hm' : ∀ i, ∃ j, h.eigenvalues j = s i / ((D:ℝ) * Real.sqrt 2) := by
    intro i
    obtain ⟨j,hj⟩ := hm i
    exact ⟨j,(eq_div_iff (by positivity)).mpr ((mul_comm _ _).trans hj)⟩
  simpa only [Fintype.card_fin] using
    even_odd_matching G ht h hr s hpos P D hD hp hfactor hm' k hk (by simpa using ha)

#print axioms spectral_lift
#print axioms irrational_of_odd_coeff
end ForestTransfer
