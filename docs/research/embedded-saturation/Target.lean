import Mathlib

def StanleyPartition (t : List ℕ) : Prop :=
  (∀ a ∈ t, 0 < a) ∧ t.Pairwise (· ≥ ·)

def StanleyType (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (M : Type) [AddCommGroup M] [Module R M] (t : List ℕ) : Prop :=
  Nonempty (M ≃ₗ[R] ((i : Fin t.length) →
    R ⧸ (IsLocalRing.maximalIdeal R ^ t.get i)))

def wishpool_target_prop : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Finite (IsLocalRing.ResidueField R)]
    (M : Type) [AddCommGroup M] [Module R M] [Finite M]
    (l a b : List ℕ), StanleyPartition l → StanleyPartition a → StanleyPartition b →
    ∀ n : ℕ, 0 < n → ∀ N : Submodule R M,
      StanleyType R M (l.map (n * ·)) →
      StanleyType R N (a.map (n * ·)) →
      StanleyType R (M ⧸ N) (b.map (n * ·)) →
        ∃ L : Submodule R M, StanleyType R L l ∧
          StanleyType R (N.comap L.subtype) a ∧ StanleyType R (L ⧸ N.comap L.subtype) b
