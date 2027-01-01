import Graph296
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation

theorem hub_global_adj (i : Hub) (g : Fin 2) :
    G296.Adj (e296.symm (.inl i)) (e296.symm (.inr (.inr g))) := by
  simp [G296]
  trivial

theorem connected : G296.Connected := by
  let a := e296.symm (.inr (.inr 0))
  have hr (v : Node) : G296.Reachable a (e296.symm v) := by
    cases v with
    | inl i => exact (hub_global_adj i 0).symm.reachable
    | inr t =>
      cases t with
      | inr g =>
        exact (hub_global_adj (0,0) 0).symm.reachable.trans (hub_global_adj (0,0) g).reachable

      | inl t =>
        apply (hub_global_adj (t.1,0) 0).symm.reachable.trans
        apply SimpleGraph.Adj.reachable
        simp [G296]
        rfl
  refine ⟨?_⟩
  intro x y
  simpa using (hr (e296 x)).symm.trans (hr (e296 y))

#print axioms connected
end D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation
