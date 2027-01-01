import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-- The same windows on a natural-number indexed layering, as in §1.2. -/
def twoLayerNatWindow {V : Type} (label : V → ℕ) (i : ℕ) : Set V :=
  {v | label v = i ∨ label v = i + 1}

/-- The source recurrence written with all natural-number window indices. -/
inductive LayTwoLENat : {V : Type} → SimpleGraph V → ℕ → Prop
  | complete {V : Type} {G : SimpleGraph V} {d : ℕ}
      (hc : G = ⊤) (hcard : Nat.card V ≤ d) : LayTwoLENat G d
  | components {V : Type} {G : SimpleGraph V} {d : ℕ} (hdisc : ¬ G.Connected)
      (hsub : ∀ C : G.ConnectedComponent, LayTwoLENat C.toSimpleGraph d) : LayTwoLENat G d
  | delete {V : Type} {G : SimpleGraph V} {d : ℕ}
      (hc : G.Connected) (hn : G ≠ ⊤) (v : V)
      (hsub : LayTwoLENat (G.induce ({v}ᶜ : Set V)) d) : LayTwoLENat G (d + 1)
  | windows {V : Type} {G : SimpleGraph V} {d : ℕ}
      (hc : G.Connected) (hn : G ≠ ⊤) (label : V → ℕ)
      (hlayer : ∀ ⦃u v⦄, G.Adj u v → label u ≤ label v + 1 ∧ label v ≤ label u + 1)
      (hproper : ∀ i, twoLayerNatWindow label i ≠ Set.univ)
      (hsub : ∀ i, LayTwoLENat (G.induce (twoLayerNatWindow label i)) d) :
      LayTwoLENat G (d + 1)

/-- Exact upper envelope in the natural-index model. The second conjunct
says that every strictly smaller nonnegative rational density is exceeded
by a finite witness. -/
def wishpool_target_prop : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    (∀ (V : Type) [Finite V] (G : SimpleGraph V),
      LayTwoLENat G d → Nat.card G.edgeSet ≤ 2^(d-2) * Nat.card V) ∧
    (∀ p q : ℕ, p < q * 2^(d-2) →
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
        LayTwoLENat G d ∧ p * Nat.card V < q * Nat.card G.edgeSet)

