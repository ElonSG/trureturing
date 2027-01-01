import CostResult

open CostGraph CostCounts CostResult

example : G.IsTree ∧ Fintype.card V = 99 :=
  ⟨CostGraph.tree, vertex_count⟩

example : IsLeast {m : ℕ | ∃ S : Finset V, Determines G S ∧ S.card = m} 17 :=
  determining_exact

example : IsLeast {m : ℕ | ∃ (c : V → Fin 2) (z : Fin 2),
    Distinguishes G c ∧ (colorClass c z).card = m} 49 :=
  cost_exact

example : IsLeast {m : ℕ | ∃ F : Finset (Fin 5 → Fin 2), F.card = 17 ∧ weight F = m} 28 :=
  binary_weight_exact

example : ¬ conjecture41 := refutation

#print axioms CostResult.refutation
