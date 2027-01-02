import EvenScale
import ForestBridge

namespace ForestTransfer
open Matrix Polynomial
open D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation

/-- Use the edge normalization D divided by the positive square root of two.
Only one edge with integral squared weight is needed to justify the change of scale. -/
theorem irrational_of_odd_coeff_div_sqrt {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ht : G.IsAcyclic) (h : (diminishedSomborMatrix G).IsHermitian)
    (D : ℕ) (hD : 0 < D) (i j : Fin n) (he : G.Adj i j) (q : ℕ)
    (hw : D ^ 2 * (G.degree i ^ 2 + G.degree j ^ 2) =
      2 * (G.degree i + G.degree j) ^ 2 * q)
    (P : ℤ[X]) (d : ℕ) (hp : P.Monic) (h0 : P.coeff 0 ≠ 0)
    (hc : (∏ i, (X - C ((D:ℝ) / Real.sqrt 2 * h.eigenvalues i))) =
      (X:ℝ[X])^d * (P.map (algebraMap ℤ ℝ)).comp (X^2))
    (k : ℕ) (hk : Odd k) (ha : k ≤ P.natDegree)
    (hs : ¬ Even (P.coeff (P.natDegree-k))) : Irrational (diminishedSomborEnergy G) := by
  have hdeg : 0 < G.degree i := (G.degree_pos_iff_exists_adj i).mpr ⟨j, he⟩
  obtain ⟨m, hm⟩ := ForestParity.even_scale hdeg hw
  have hpos : 0 < m := by omega
  have hscale : (D : ℝ) / Real.sqrt 2 = (m:ℝ) * Real.sqrt 2 := by
    rw [hm, Nat.cast_mul, Nat.cast_ofNat, div_eq_iff (by positivity), mul_assoc,
      ← sq, Real.sq_sqrt (by norm_num), mul_comm]
  rw [hscale] at hc
  exact irrational_of_odd_coeff G ht h m hpos P d hp h0 hc k hk ha hs

#print axioms irrational_of_odd_coeff_div_sqrt
end ForestTransfer
