import DomGraph
import DomGame

namespace DomSharp

open DomGraph DomGraph.Vertex DomGame Finset SimpleGraph

variable {b D : ℕ}

private theorem empty_block (P : Finset (Vertex b D)) (hP : P.card < b * D) :
    ∃ i j, Disjoint (block i j) P := by
  classical
  by_contra! h
  have ex (ij : Fin b × Fin D) : ∃ v ∈ P, v ∈ block ij.1 ij.2 := by
    obtain ⟨v,hv,hvP⟩ := Finset.not_disjoint_iff.mp (h ij.1 ij.2)
    exact ⟨v,hvP,hv⟩
  let f (ij : Fin b × Fin D) : P := ⟨(ex ij).choose,(ex ij).choose_spec.1⟩
  have hf : Function.Injective f := by
    intro x y e
    have hxy : (f x).val = (f y).val := congrArg Subtype.val e
    have hx := (mem_block_iff _ _ _).mp (ex x).choose_spec.2
    have hy := (mem_block_iff _ _ _).mp (ex y).choose_spec.2
    change index (f x).val = some x at hx
    change index (f y).val = some y at hy
    rw [hxy, hy] at hx
    exact (Option.some.inj hx).symm
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at hc
  omega

private theorem rootOpening :
    Legal (∅ : Finset (Vertex b D)) ∅ b (rootSet b D) := by
  have hsub : rootSet b D ⊆ DomGame.Free (∅ : Finset (Vertex b D)) ∅ := by
    simp [DomGame.Free]
  have hc := card_le_card hsub
  rw [roots_card] at hc
  exact ⟨hsub, (roots_card (b := b) (D := D)).trans (min_eq_left hc).symm⟩
private theorem dominates_or_blocked_exclusive {S P : Finset (Vertex b D)}
    {i : Fin b} {j : Fin D}
    (hr : root i ∈ S) (hP : Disjoint S P) (hB : Disjoint (block i j) P) :
    ¬ Dominates (graph b D) P := by
  intro h
  obtain ⟨v,hv,hvP⟩ := h (child i j)
  rw [closed, block_closed i j] at hv
  rcases mem_insert.mp hv with rfl | hm
  · exact Finset.disjoint_left.mp hP hr hvP
  · exact Finset.disjoint_left.mp hB hm hvP

/-- Staller's first two moves prevent a Dominator winning strategy below bD. -/
theorem lower (hb : 2 ≤ b) (a : ℕ) (ha : a < b * D) :
    ¬ DomWins (graph b D) a b true ∅ ∅ := by
  let R := rootSet b D
  let i₀ : Fin b := ⟨0, by omega⟩
  have hR : Legal (∅ : Finset (Vertex b D)) ∅ b R := rootOpening
  intro hw
  cases hw with
  | won h =>
      obtain ⟨v,_,hv⟩ := h (root i₀)
      exact notMem_empty v hv
  | staller _ h =>
      have hr : DomWins (graph b D) a b false R ∅ := by simpa using h R hR
      cases hr with
      | won h =>
          obtain ⟨v,_,hv⟩ := h (root i₀)
          exact notMem_empty v hv
      | dominator hNotBlock hLegal hNext =>
          rename_i P
          have hPa : P.card ≤ a := hLegal.2.trans_le (Nat.min_le_left _ _)
          obtain ⟨i,j,hB⟩ := empty_block P (hPa.trans_lt ha)
          have hRP : Disjoint R P := Finset.disjoint_left.mpr fun v hv hp =>
            (mem_free.mp (hLegal.1 hp)).1 hv
          have hRmem : root i ∈ R := (mem_roots_iff _).mpr rfl
          have hnD := dominates_or_blocked_exclusive hRmem hRP hB
          have hBM : Legal R P b (block i j) := by
            have hsub : block i j ⊆ DomGame.Free R P := by
              intro v hv
              refine mem_free.mpr ⟨?_, fun hp => Finset.disjoint_left.mp hB hv hp⟩
              intro hRv
              have hx := (mem_roots_iff _).mp hRv
              rw [(mem_block_iff _ _ _).mp hv] at hx
              contradiction
            refine ⟨hsub, ?_⟩
            have hcard := card_le_card hsub
            rw [block_card (by omega)] at hcard ⊢
            rw [min_eq_left hcard]
          have hNext' : DomWins (graph b D) a b true R P := by simpa using hNext
          cases hNext' with
          | won h => exact hnD h
          | staller _ h =>
              have hBan : Blocked (graph b D) (R ∪ block i j) := by
                refine ⟨child i j, ?_⟩
                rw [closed, block_closed i j]
                exact insert_subset_iff.mpr ⟨mem_union_left _ hRmem, subset_union_right⟩
              exact not_wins_blocked (legal_staller_disjoint hRP hBM) hBan (h _ hBM)

/-- A graph with the prescribed degree parameters attains the bound in Problem 1. -/
theorem result (b D : ℕ) (hb : 2 ≤ b) (hD : b ≤ D) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj),
      G.Connected ∧ G.minDegree = b ∧ G.maxDegree = D ∧
      IsLeast {a : ℕ | 0 < a ∧ DomWins G a b true ∅ ∅} (b*D) := by
  let i₀ : Fin b := ⟨0, by omega⟩
  let j₀ : Fin D := ⟨0, by omega⟩
  have : Nonempty (Vertex b D) := ⟨root i₀⟩
  have hlo (v : Vertex b D) : b ≤ (graph b D).degree v := by
    cases v with
    | root i => rw [root_degree]; exact hD
    | child i j => rw [child_degree (by omega)]
    | tip i j t => rw [tip_degree (by omega)]
  have hhi (v : Vertex b D) : (graph b D).degree v ≤ D := by
    cases v with
    | root i => rw [root_degree]
    | child i j => rw [child_degree (by omega)]; exact hD
    | tip i j t => rw [tip_degree (by omega)]; exact hD
  have hmin : (graph b D).minDegree = b := by
    apply le_antisymm _ ((graph b D).le_minDegree_of_forall_le_degree b hlo)
    simpa only [child_degree (show 0 < b by omega)] using (graph b D).minDegree_le_degree (child i₀ j₀)
  have hmax : (graph b D).maxDegree = D := by
    apply le_antisymm
    · exact (graph b D).maxDegree_le_of_forall_degree_le D hhi
    · simpa only [root_degree] using (graph b D).degree_le_maxDegree (root i₀)
  refine ⟨Vertex b D, inferInstance, inferInstance, graph b D, inferInstance,
    graph_connected hb hD, hmin, hmax, ?_, ?_⟩
  · exact ⟨Nat.mul_pos (by omega) (by omega), upper (by omega) hlo hhi⟩
  · intro a h
    exact le_of_not_gt (fun ha => lower hb a ha h.2)

end DomSharp

#print axioms DomSharp.lower
#print axioms DomSharp.result
