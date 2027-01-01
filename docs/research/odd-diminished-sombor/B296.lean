import D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation

namespace D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation

abbrev Hub := Fin 21 × Fin 4
abbrev Tip := (Fin 21 × Fin 10) ⊕ Fin 2
abbrev Node := Hub ⊕ Tip

noncomputable def B : Matrix Hub Tip ℝ :=
  fun i j => match j with
    | .inl t => if i.1 = t.1 then Real.sqrt 10 / 4 else 0
    | .inr _ => Real.sqrt 2 * 5 / 8

end D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation
