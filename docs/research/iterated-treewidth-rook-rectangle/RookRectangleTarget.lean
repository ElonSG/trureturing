import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Prod

/-- The tree-decomposition conditions of Section 1.1, with a finite index tree. -/
def isFiniteTreeDecomposition {V : Type} (G : SimpleGraph V)
    {m : ℕ} (tree : SimpleGraph (Fin m)) (bag : Fin m → Set V) : Prop :=
  tree.IsTree ∧
    (∀ ⦃u v⦄, G.Adj u v → ∃ x, u ∈ bag x ∧ v ∈ bag x) ∧
    (∀ v, (tree.induce {x | v ∈ bag x}).Connected)

/-- The square rook graph, with row and column labels in \(\mathrm{Fin}\ n\). -/
def squareRookGraph (n : ℕ) : SimpleGraph (Fin n × Fin n) :=
  SimpleGraph.boxProd ⊤ ⊤

/-- A rectangle with at least \`k\` rows and at least \`k\` columns. -/
def hasRookRectangle {n : ℕ} (k : ℕ) (B : Set (Fin n × Fin n)) : Prop :=
  ∃ r c : Finset (Fin n), k ≤ r.card ∧ k ≤ c.card ∧
    ∀ i ∈ r, ∀ j ∈ c, (i,j) ∈ B

/-- Exact universal rectangle size in tree-decompositions of square rook graphs.
For every positive board order, the guaranteed side is ceil(n/3), and
there is a finite star decomposition that admits no larger guarantee. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 0 < n →
    (∀ (W : Type) (T : SimpleGraph W) (bag : W → Set (Fin n × Fin n)),
      T.IsTree →
      (∀ ⦃u v⦄, (squareRookGraph n).Adj u v → ∃ x, u ∈ bag x ∧ v ∈ bag x) →
      (∀ v, (T.induce {x | v ∈ bag x}).Connected) →
      ∃ x, hasRookRectangle ((n + 2) / 3) (bag x)) ∧
    (∃ (m : ℕ) (T : SimpleGraph (Fin m)) (bag : Fin m → Set (Fin n × Fin n)),
      isFiniteTreeDecomposition (squareRookGraph n) T bag ∧
      ∀ x, ¬ hasRookRectangle ((n + 2) / 3 + 1) (bag x))

