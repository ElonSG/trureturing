import Moments296
import Connected296

namespace D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation

/-- The literal energy on a connected 296-vertex graph with an edge is 225. -/
theorem energy_296 : diminishedSomborEnergy G296 = 225 := by
  have h : (diminishedSomborMatrix G296).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    simp only [Matrix.transpose_apply,diminishedSomborMatrix,G296.adj_comm,add_comm]
  exact energy_reindex h e296 entries

theorem connected_counterexample :
    ∃ G : SimpleGraph (Fin 296), ∃ _ : DecidableRel G.Adj, G.Connected ∧
      (∃ i j, G.Adj i j) ∧ diminishedSomborEnergy G = (↑(225 : ℤ) : ℝ) := by
  refine ⟨G296, inferInstance, connected, has_edge, ?_⟩
  exact_mod_cast energy_296

/-- Task 4 in the follow-up to MathDB 369710. -/
theorem odd_integer_energy :
    ∃ G : SimpleGraph (Fin 296), ∃ _ : DecidableRel G.Adj, G.Connected ∧
      (∃ i j, G.Adj i j) ∧ ∃ z : ℤ, Odd z ∧ diminishedSomborEnergy G = (z : ℝ) := by
  obtain ⟨G,inst,hc,he,hen⟩ := connected_counterexample
  exact ⟨G,inst,hc,he,225,⟨112,by norm_num⟩,hen⟩

#print axioms connected_counterexample
#print axioms odd_integer_energy
end D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation
