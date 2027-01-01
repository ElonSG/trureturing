import ABCHub

namespace ABCRefutation

open ABCGeometry ABCHub Finset SimpleGraph

/-- All labelled connected simple graphs having the specified degree at each vertex. -/
noncomputable def realizations {n : ℕ} (d : Fin n → ℕ) :
    Finset (SimpleGraph (Fin n)) := by
  classical
  exact univ.filter fun G => G.Connected ∧ ∀ u, (G.neighborSet u).ncard = d u

theorem mem_realizations {n : ℕ} {d : Fin n → ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] :
    G ∈ realizations d ↔ G.Connected ∧ ∀ u, G.degree u = d u := by
  simp [realizations, SimpleGraph.ncard_neighborSet]

attribute [irreducible] realizations

noncomputable def above {n : ℕ} (d : Fin n → ℕ) (t : ℝ) :
    Finset (SimpleGraph (Fin n)) := by
  classical
  exact (realizations d).filter fun G => t < (diameter G : ℝ)

/-- Upper-tail probability in the uniform distribution on a nonempty realization set. -/
noncomputable def tail {n : ℕ} (d : Fin n → ℕ) (t : ℝ) : ℚ :=
  ((above d t).card : ℚ) / (realizations d).card

def degreeCount {n : ℕ} (d : Fin n → ℕ) (k : ℕ) : ℕ :=
  (univ.filter fun i => d i = k).card

def surplus {n : ℕ} (d : Fin n → ℕ) : ℚ :=
  1 + (↑(∑ i, d i) : ℚ) / 2 - n

/-- Addario-Berry and Crudele, arXiv:2507.10759v3, Conjecture 2.
The two label sets may have different sizes. -/
def conjecture2 : Prop :=
  ∀ {n m : ℕ} (d : Fin n → ℕ) (d' : Fin m → ℕ),
    (∀ i, 0 < d i) → Even (∑ i, d i) →
    (∀ i, 0 < d' i) → Even (∑ i, d' i) →
    (realizations d).Nonempty → (realizations d').Nonempty →
    surplus d = surplus d' → degreeCount d 1 = degreeCount d' 1 →
    degreeCount d 2 = degreeCount d' 2 → (∀ i, d i ≤ 3) →
    ∀ t : ℝ, tail d' t ≤ tail d t

private theorem low_mem : lowGraph ∈ realizations lowDegrees :=
  (mem_realizations (G := lowGraph) (d := lowDegrees)).mpr ⟨low_witness.1, low_witness.2.2⟩

private theorem high_mem : highGraph ∈ realizations highDegrees :=
  (mem_realizations (G := highGraph) (d := highDegrees)).mpr high_witness

theorem low_realizations_nonempty : (realizations lowDegrees).Nonempty := ⟨lowGraph, low_mem⟩

theorem high_realizations_nonempty : (realizations highDegrees).Nonempty := ⟨highGraph, high_mem⟩

theorem low_tail_lt_one : tail lowDegrees 3 < 1 := by
  classical
  have hnot : lowGraph ∉ above lowDegrees 3 := by
    have hb : (diameter lowGraph : ℝ) ≤ 3 := by exact_mod_cast low_witness.2.1
    intro hm
    exact (not_lt_of_ge hb) ((mem_filter.mp hm).2)
  have hsub : above lowDegrees 3 ⊆ realizations lowDegrees := filter_subset _ _
  have hstrict : above lowDegrees 3 ⊂ realizations lowDegrees := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
    intro h
    exact hnot (h.symm ▸ low_mem)
  have hcard := card_lt_card hstrict
  have hp : (0 : ℚ) < (realizations lowDegrees).card := by
    exact_mod_cast card_pos.mpr low_realizations_nonempty
  exact (div_lt_one hp).mpr (by exact_mod_cast hcard)

theorem high_tail_one : tail highDegrees 3 = 1 := by
  classical
  have he : above highDegrees 3 = realizations highDegrees := by
    unfold above
    apply filter_eq_self.mpr
    intro G hG
    have hmem := (mem_realizations (G := G)).mp hG
    exact_mod_cast high_diameter G hmem.2 hmem.1
  unfold tail
  rw [he]
  have hp := card_pos.mpr high_realizations_nonempty
  apply div_self
  exact_mod_cast hp.ne'

theorem refutation : ¬ conjecture2 := by
  intro h
  have hsum : (∑ i, lowDegrees i) = 20 := by decide
  have hsum' : (∑ i, highDegrees i) = 18 := by decide
  have hEven : Even (∑ i, lowDegrees i) := hsum.symm ▸ ⟨10, rfl⟩
  have hEven' : Even (∑ i, highDegrees i) := hsum'.symm ▸ ⟨9, rfl⟩
  have hs : surplus lowDegrees = surplus highDegrees := by
    norm_num [surplus, hsum, hsum']
  have h₁ : degreeCount lowDegrees 1 = degreeCount highDegrees 1 := by decide
  have h₂ : degreeCount lowDegrees 2 = degreeCount highDegrees 2 := by decide
  have hp := h lowDegrees highDegrees (by decide) hEven (by decide) hEven'
    low_realizations_nonempty high_realizations_nonempty hs h₁ h₂ (by decide) 3
  rw [high_tail_one] at hp
  exact (not_le_of_gt low_tail_lt_one) hp

end ABCRefutation

#print axioms ABCRefutation.refutation
#print axioms ABCRefutation.high_tail_one
#print axioms ABCRefutation.low_tail_lt_one
