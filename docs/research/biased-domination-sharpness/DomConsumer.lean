import DomSharp

open DomGraph DomGame

example (b D : ℕ) (hb : 2 ≤ b) (hD : b ≤ D) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj),
      G.Connected ∧ G.minDegree = b ∧ G.maxDegree = D ∧
      IsLeast {a : ℕ | 0 < a ∧ DomWins G a b true ∅ ∅} (b*D) :=
  DomSharp.result b D hb hD

example : ¬ DomWins (graph 2 2) 3 2 true ∅ ∅ :=
  DomSharp.lower (by decide) 3 (by decide)

#print axioms DomSharp.result
