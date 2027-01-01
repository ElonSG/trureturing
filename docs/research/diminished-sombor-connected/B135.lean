import D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation

namespace D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation

abbrev Hub := Fin 6 × Fin 10
abbrev Tip := (Fin 6 × Fin 9) ⊕ Fin 21
abbrev Node := Hub ⊕ Tip

noncomputable def B : Matrix Hub Tip ℝ :=
  fun i j => match j with
    | .inl t => if i.1 = t.1 then Real.sqrt 10 / 4 else 0
    | .inr _ => Real.sqrt 5 / 3

end D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation
