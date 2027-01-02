import PathEnergy
import TreeObstruction
import Mathlib.Tactic.FinCases

open SimpleGraph
open D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation

namespace WeightedPath

private theorem path_two : pathGraph 2 = starGraph (0 : Fin 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private theorem path_three : pathGraph 3 = starGraph (1 : Fin 3) := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private theorem energy_eq_of_eq {n : ℕ} {G H : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G = H) :
    diminishedSomborEnergy G = diminishedSomborEnergy H := by
  subst H
  congr 1

/-- Each finite path with at least one edge has irrational diminished Sombor energy. -/
theorem all_paths (n : ℕ) (hn : 2 ≤ n) :
    Irrational (diminishedSomborEnergy (pathGraph n)) := by
  by_cases h : 4 ≤ n
  · exact at_least_four h
  have h23 : n = 2 ∨ n = 3 := by omega
  rcases h23 with rfl | rfl
  · rw [energy_eq_of_eq path_two]
    exact TreeEnergy.star (m := 1) (by decide) 0
  · rw [energy_eq_of_eq path_three]
    exact TreeEnergy.star (m := 2) (by decide) 1

#print axioms all_paths
end WeightedPath
