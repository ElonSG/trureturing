import ABCGeometry

namespace ABCHub

open ABCGeometry SimpleGraph Finset

private abbrev Outer := {v : Fin 8 // v ≠ 0}

private def outerGraph (G : SimpleGraph (Fin 8)) : SimpleGraph Outer :=
  G.induce {v | v ≠ 0}

private instance outerDec (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj] :
    DecidableRel (outerGraph G).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj u.val v.val))

private theorem reach_outer {G : SimpleGraph (Fin 8)} {u v : Outer}
    (h : u.val = v.val ∨ G.Adj u.val v.val) : (outerGraph G).Reachable u v := by
  rcases h with he | ha
  · rw [Subtype.ext he]
  · exact Adj.reachable ha

/-- A shortcut of length at most three between different components after deleting
zero must pass through zero. If the destination does not neighbor zero, the last
two edges must be zero to a neighbor, then that neighbor to the destination. -/
private theorem shortcut {G : SimpleGraph (Fin 8)} {u v : Outer}
    (hv : ¬G.Adj 0 v.val) (hn : Near3 G u.val v.val)
    (hr : ¬(outerGraph G).Reachable u v) :
    G.Adj 0 u.val ∧ ∃ y : Outer, G.Adj 0 y.val ∧ (outerGraph G).Adj y v := by
  obtain ⟨x,y,hx,hxy,hy⟩ := hn
  have hy0 : y ≠ 0 := by
    intro h
    subst y
    exact hy.elim (fun e => v.property e.symm) hv
  let b : Outer := ⟨y,hy0⟩
  by_cases ex : x = 0
  · subst x
    have hu0 := hx.elim (fun e => (u.property e).elim) Adj.symm
    have hby := hxy.elim (fun e => (hy0 e.symm).elim) id
    have hbv : (outerGraph G).Adj b v :=
      hy.elim (fun e => (hv (e ▸ hby)).elim) id
    exact ⟨hu0,b,hby,hbv⟩
  · let a : Outer := ⟨x,ex⟩
    have ha : (outerGraph G).Reachable u a := reach_outer hx
    have hab : (outerGraph G).Reachable a b := reach_outer hxy
    have hb : (outerGraph G).Reachable b v := reach_outer hy
    exact (hr (ha.trans (hab.trans hb))).elim

private theorem outer_degree (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj] (u : Outer) :
    (outerGraph G).degree u = G.degree u.val - if G.Adj 0 u.val then 1 else 0 := by
  have h := congrArg Finset.card
    (G.map_neighborFinset_induce (s := {v | v ≠ 0}) u)
  simp only [Finset.card_map, card_neighborFinset_eq_degree] at h
  have he : G.neighborFinset u.val ∩ ({v | v ≠ 0} : Set (Fin 8)).toFinset =
      (G.neighborFinset u.val).erase 0 := by
    ext v
    simp [and_comm]
  rw [← SimpleGraph.ncard_neighborSet] at h
  rw [← SimpleGraph.ncard_neighborSet]
  rw [he, card_erase_eq_ite] at h
  by_cases hu : G.Adj 0 u.val
  · simpa only [outerGraph, G.mem_neighborFinset, ite_eq_left hu.symm, ite_eq_left hu, card_neighborFinset_eq_degree] using h
  · have hn : ¬G.Adj u.val 0 := fun h => hu h.symm
    simpa only [outerGraph, G.mem_neighborFinset, ite_eq_right hn, ite_eq_right hu, Nat.sub_zero, card_neighborFinset_eq_degree] using h

private theorem hub_neighbor_count (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj] :
    (univ.filter (fun u : Outer => G.Adj 0 u.val)).card = G.degree 0 := by
  change _ = (G.neighborFinset 0).card
  refine Finset.card_bij (fun u _ => u.val) ?_ ?_ ?_
  · intro u hu
    exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp hu).2
  · intro u _ v _ e
    exact Subtype.ext e
  · intro v hv
    have ha := (G.mem_neighborFinset _ _).mp hv
    exact ⟨⟨v,ha.ne.symm⟩, mem_filter.mpr ⟨mem_univ _,ha⟩, rfl⟩

/-- In every graph with the primed degree sequence, some pair of vertices
requires more than three steps, whenever the graph is connected. -/
theorem high_diameter (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj]
    (hd : ∀ v, G.degree v = highDegrees v) (hc : G.Connected) :
    3 < diameter G := by
  let H := outerGraph G
  let A : Finset Outer := univ.filter (fun u => G.Adj 0 u.val)
  let B : Finset Outer := univ.filter (fun u => ¬G.Adj 0 u.val)
  have hA : A.card = 4 := (hub_neighbor_count G).trans (by simpa [highDegrees] using hd 0)
  have hN : Fintype.card Outer = 7 := by decide
  have hB : B.card = 3 := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset Outer))
      (fun u => G.Adj 0 u.val)
    change A.card + B.card = (univ : Finset Outer).card at h
    rw [card_univ, hN, hA] at h
    omega
  have hAdeg (u : Outer) (hu : u ∈ A) : H.degree u = 1 := by
    have ha := (mem_filter.mp hu).2
    simp [H, outer_degree, ha, hd, highDegrees, u.property]
  have hBdeg (u : Outer) (hu : u ∈ B) : H.degree u = 2 := by
    have ha := (mem_filter.mp hu).2
    simp [H, outer_degree, ha, hd, highDegrees, u.property]
  have hsum : ∑ u, H.degree u = 10 := by
    rw [← sum_filter_add_sum_filter_not univ (fun u : Outer => G.Adj 0 u.val) (fun u => H.degree u)]
    change (∑ u ∈ A, H.degree u) + (∑ u ∈ B, H.degree u) = 10
    rw [sum_congr rfl hAdeg, sum_congr rfl hBdeg]
    simp [hA, hB]
  have hEdges : H.edgeFinset.card = 5 := by
    have he := H.sum_degrees_eq_twice_card_edges
    omega
  have hDisconnected : ¬H.Connected := by
    intro hcon
    have h := hcon.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← H.edgeFinset_card,
      hN, hEdges] at h
    omega
  by_contra! hSmall
  have hshort : ∀ u v, Near3 G u v := fun u v =>
    (near3_iff_dist hc u v).mpr (diameter_le_iff.mp hSmall u v)
  obtain ⟨z,hz⟩ : B.Nonempty := card_pos.mp (by omega)
  have hreach (u : Outer) (hu : u ∈ B) : H.Reachable z u := by
    by_contra hn
    exact (mem_filter.mp hz).2 (shortcut (mem_filter.mp hu).2 (hshort z.val u.val) hn).1
  have hout : ∃ a : Outer, ¬H.Reachable z a := by
    by_contra! h
    apply hDisconnected
    exact { preconnected := fun u v => (h u).symm.trans (h v), nonempty := ⟨z⟩ }
  obtain ⟨a,ha⟩ := hout
  have outside_mem_A (u : Outer) (hu : ¬H.Reachable z u) : u ∈ A := by
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    by_contra h
    exact hu (hreach u (mem_filter.mpr ⟨mem_univ _, h⟩))
  have haA := outside_mem_A a ha
  obtain ⟨b,hab⟩ : ∃ b, H.Adj a b :=
    exists_adj_iff_not_isIsolated.mpr ((H.degree_pos a).mp (by rw [hAdeg a haA]; decide))
  have hb : ¬H.Reachable z b := fun h => ha (h.trans hab.symm.reachable)
  have hbA := outside_mem_A b hb
  let T := (A.erase a).erase b
  have hbErase : b ∈ A.erase a := mem_erase.mpr ⟨hab.ne.symm, hbA⟩
  have hT : T.card = 2 := by
    change ((A.erase a).erase b).card = 2
    rw [card_erase_of_mem hbErase, card_erase_of_mem haA, hA]
  have link (u : B) : ∃ w : Outer, w ∈ T ∧ H.Adj w u.val := by
    have hzu := hreach u.val u.property
    have hna : ¬H.Reachable a u.val := fun h => ha (hzu.trans h.symm)
    obtain ⟨_,w,hwa,hwu⟩ := shortcut (mem_filter.mp u.property).2 (hshort a.val u.val.val) hna
    have hw := hzu.trans hwu.symm.reachable
    have hwa' : w ∈ A := mem_filter.mpr ⟨mem_univ _, hwa⟩
    have hwa₁ : w ≠ a := fun e => ha (e ▸ hw)
    have hwb₁ : w ≠ b := fun e => hb (e ▸ hw)
    exact ⟨w, mem_erase.mpr ⟨hwb₁, mem_erase.mpr ⟨hwa₁,hwa'⟩⟩, hwu⟩
  let f (u : B) : T := ⟨(link u).choose, (link u).choose_spec.1⟩
  have hf : Function.Injective f := by
    intro u v h
    have he : (f u).val = (f v).val := congrArg Subtype.val h
    have hSu : H.Adj (f u).val u.val := (link u).choose_spec.2
    have hSv : H.Adj (f u).val v.val := he ▸ (link v).choose_spec.2
    have hdeg := hAdeg (f u).val (mem_erase.mp (mem_erase.mp (f u).property).2).2
    have hcard : (H.neighborFinset (f u).val).card ≤ 1 := by
      rw [card_neighborFinset_eq_degree, hdeg]
    exact Subtype.ext (card_le_one_iff.mp hcard
      ((H.mem_neighborFinset _ _).mpr hSu) ((H.mem_neighborFinset _ _).mpr hSv))
  have hi := Fintype.card_le_of_injective f hf
  simp [hB, hT] at hi

end ABCHub

#print axioms ABCHub.high_diameter
