import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-- A two-layer starred BFS certificate follows the four rules in §1.2. -/
inductive BfsTwoStarLE : {V : Type} → SimpleGraph V → ℕ → Prop
  | complete {V : Type} {G : SimpleGraph V} {d : ℕ}
      (h : G = ⊤) : BfsTwoStarLE G d
  | components {V : Type} {G : SimpleGraph V} {d : ℕ}
      (h : ¬ G.Connected) (sub : ∀ C : G.ConnectedComponent, BfsTwoStarLE C.toSimpleGraph d) :
      BfsTwoStarLE G d
  | delete {V : Type} {G : SimpleGraph V} {d : ℕ}
      (hc : G.Connected) (hn : G ≠ ⊤) (v : V)
      (sub : BfsTwoStarLE (G.induce ({v}ᶜ : Set V)) d) : BfsTwoStarLE G (d+1)
  | windows {V : Type} {G : SimpleGraph V} {d : ℕ}
      (hc : G.Connected) (hn : G ≠ ⊤) (v : V)
      (proper : ∀ i : ℕ, {u | G.dist v u = i ∨ G.dist v u = i+1} ≠ Set.univ)
      (sub : ∀ i : ℕ, BfsTwoStarLE (G.induce {u | G.dist v u = i ∨ G.dist v u = i+1}) d) :
      BfsTwoStarLE G (d+1)

/-- An unstarred arbitrary-layer certificate follows the natural-index
recurrence of §1.2. -/
inductive LayTwoBound : {V : Type} → SimpleGraph V → ℕ → Prop
  | complete {V : Type} {G : SimpleGraph V} {d : ℕ}
      (hc : G = ⊤) (hcard : Nat.card V ≤ d) : LayTwoBound G d
  | components {V : Type} {G : SimpleGraph V} {d : ℕ} (hd : ¬ G.Connected)
      (sub : ∀ C : G.ConnectedComponent, LayTwoBound C.toSimpleGraph d) : LayTwoBound G d
  | delete {V : Type} {G : SimpleGraph V} {d : ℕ}
      (hc : G.Connected) (hn : G ≠ ⊤) (r : V)
      (sub : LayTwoBound (G.induce ({r}ᶜ : Set V)) d) : LayTwoBound G (d+1)
  | windows {V : Type} {G : SimpleGraph V} {d : ℕ}
      (hc : G.Connected) (hn : G ≠ ⊤) (label : V → ℕ)
      (hedge : ∀ ⦃u v⦄, G.Adj u v → label u ≤ label v+1 ∧ label v ≤ label u+1)
      (hproper : ∀ i : ℕ, {v | label v = i ∨ label v = i+1} ≠ Set.univ)
      (sub : ∀ i : ℕ, LayTwoBound (G.induce {v | label v = i ∨ label v = i+1}) d) :
      LayTwoBound G (d+1)

/-- The arbitrary-layer rules with complete graphs at budget zero. -/
inductive LayTwoStarBound : {V : Type} → SimpleGraph V → ℕ → Prop
  | complete {V : Type} {G : SimpleGraph V} {d : ℕ} (hc : G = ⊤) : LayTwoStarBound G d
  | components {V : Type} {G : SimpleGraph V} {d : ℕ} (hd : ¬ G.Connected)
      (sub : ∀ C : G.ConnectedComponent, LayTwoStarBound C.toSimpleGraph d) :
      LayTwoStarBound G d
  | delete {V : Type} {G : SimpleGraph V} {d : ℕ}
      (hc : G.Connected) (hn : G ≠ ⊤) (r : V)
      (sub : LayTwoStarBound (G.induce ({r}ᶜ : Set V)) d) : LayTwoStarBound G (d+1)
  | windows {V : Type} {G : SimpleGraph V} {d : ℕ}
      (hc : G.Connected) (hn : G ≠ ⊤) (label : V → ℕ)
      (hedge : ∀ ⦃u v⦄, G.Adj u v → label u ≤ label v+1 ∧ label v ≤ label u+1)
      (hproper : ∀ i : ℕ, {v | label v = i ∨ label v = i+1} ≠ Set.univ)
      (sub : ∀ i : ℕ, LayTwoStarBound (G.induce {v | label v = i ∨ label v = i+1}) d) :
      LayTwoStarBound G (d+1)

/-- The BFS rules with complete graphs at their order. -/
inductive BfsTwoLE : {V : Type} → SimpleGraph V → ℕ → Prop
  | complete {V : Type} {G : SimpleGraph V} {d : ℕ}
      (h : G = ⊤) (hcard : Nat.card V ≤ d) : BfsTwoLE G d
  | components {V : Type} {G : SimpleGraph V} {d : ℕ}
      (h : ¬ G.Connected) (sub : ∀ C : G.ConnectedComponent, BfsTwoLE C.toSimpleGraph d) :
      BfsTwoLE G d
  | delete {V : Type} {G : SimpleGraph V} {d : ℕ}
      (hc : G.Connected) (hn : G ≠ ⊤) (v : V)
      (sub : BfsTwoLE (G.induce ({v}ᶜ : Set V)) d) : BfsTwoLE G (d+1)
  | windows {V : Type} {G : SimpleGraph V} {d : ℕ}
      (hc : G.Connected) (hn : G ≠ ⊤) (v : V)
      (proper : ∀ i : ℕ, {u | G.dist v u = i ∨ G.dist v u = i+1} ≠ Set.univ)
      (sub : ∀ i : ℕ, BfsTwoLE (G.induce {u | G.dist v u = i ∨ G.dist v u = i+1}) d) :
      BfsTwoLE G (d+1)

/-- The least admissible certificate budget represents the numerical
arbitrary-layer parameter used in Figure 5. -/
def IsLayTwoValue {V : Type} (G : SimpleGraph V) (d : ℕ) : Prop :=
  LayTwoBound G d ∧ ∀ e < d, ¬ LayTwoBound G e

/-- The least admissible starred arbitrary-layer certificate budget. -/
def IsLayTwoStarValue {V : Type} (G : SimpleGraph V) (d : ℕ) : Prop :=
  LayTwoStarBound G d ∧ ∀ e < d, ¬ LayTwoStarBound G e

/-- Neither reverse arrow in Figure 5 holds, even on connected graphs.
The function is evaluated at the exact layering parameter and can be
arbitrary, including nonmonotone functions. -/
def wishpool_target_prop : Prop :=
    (∀ f : ℕ → ℕ, ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (d : ℕ),
      G.Connected ∧ IsLayTwoValue G d ∧ ¬ BfsTwoLE G (f d)) ∧
    (∀ f : ℕ → ℕ, ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (d : ℕ),
      G.Connected ∧ IsLayTwoStarValue G d ∧ ¬ BfsTwoStarLE G (f d))

