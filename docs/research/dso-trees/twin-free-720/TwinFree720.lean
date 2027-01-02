import FinalCore5
import CountD5
open Matrix D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation

namespace Task5

theorem energy_720 : diminishedSomborEnergy G = 720 :=
  from_counts ⟨du,dd,uu,dj,uj⟩

/-- Task 5. All open neighbourhoods are distinct, even across the two parts. -/
theorem positive_integer_without_twins :
    ∃ H : SimpleGraph (Fin 246), ∃ _ : DecidableRel H.Adj,
      H.Connected ∧ (∃ v w, H.Adj v w) ∧ Function.Injective H.neighborSet ∧
      ∃ z : ℤ, 0 < z ∧ diminishedSomborEnergy H = (z:ℝ) := by
  obtain ⟨j,hj⟩ := has_neighbor 0
  refine ⟨G,inferInstance,connected,⟨0,j,hj⟩,twin_free,720,by decide,?_⟩
  exact_mod_cast energy_720

#print axioms positive_integer_without_twins
#print axioms energy_720
end Task5
