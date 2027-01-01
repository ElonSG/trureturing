import Moments
import Connected135

namespace D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation

/-- The literal energy on a connected 135-vertex graph with an edge is 130. -/
theorem energy_135 : diminishedSomborEnergy G135 = 130 := by
  have h : (diminishedSomborMatrix G135).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    simp only [Matrix.transpose_apply,diminishedSomborMatrix,G135.adj_comm,add_comm]
  exact energy_reindex h e135 entries

theorem connected_counterexample :
    ∃ G : SimpleGraph (Fin 135), ∃ _ : DecidableRel G.Adj, G.Connected ∧
      (∃ i j, G.Adj i j) ∧ diminishedSomborEnergy G = (↑(130 : ℤ) : ℝ) := by
  refine ⟨G135, inferInstance, connected, has_edge, ?_⟩
  exact_mod_cast energy_135

#print axioms connected_counterexample
end D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation
