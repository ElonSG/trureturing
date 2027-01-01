import Graph135
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation

theorem hub_global_adj (i : Hub) (g : Fin 21) :
    G135.Adj (e135.symm (.inl i)) (e135.symm (.inr (.inr g))) := by
  simp [G135]
  trivial

theorem connected : G135.Connected := by
  let a := e135.symm (.inr (.inr 0))
  have hr (v : Node) : G135.Reachable a (e135.symm v) := by
    cases v with
    | inl i => exact (hub_global_adj i 0).symm.reachable
    | inr t =>
      cases t with
      | inr g =>
        exact (hub_global_adj (0,0) 0).symm.reachable.trans (hub_global_adj (0,0) g).reachable

      | inl t =>
        apply (hub_global_adj (t.1,0) 0).symm.reachable.trans
        apply SimpleGraph.Adj.reachable
        simp [G135]
        rfl
  refine ⟨?_⟩
  intro x y
  simpa using (hr (e135 x)).symm.trans (hr (e135 y))

#print axioms connected
end D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation
