import Mathlib

namespace DomGame

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

def closed (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  insert v (G.neighborFinset v)

lemma mem_closed (G : SimpleGraph V) [DecidableRel G.Adj] (v w : V) :
    w ∈ closed G v ↔ w = v ∨ G.Adj v w := by
  simp [closed]

lemma closed_card (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (closed G v).card = G.degree v + 1 := by
  rw [closed, card_insert_of_notMem (G.notMem_neighborFinset_self v),
    card_neighborFinset_eq_degree]

def Free (S P : Finset V) : Finset V := univ \ (S ∪ P)

@[simp] lemma mem_free {S P : Finset V} {x : V} :
    x ∈ Free S P ↔ x ∉ S ∧ x ∉ P := by simp [Free]

def Legal (S P : Finset V) (bias : ℕ) (M : Finset V) : Prop :=
  M ⊆ Free S P ∧ M.card = min bias (Free S P).card

lemma legal_exists (S P : Finset V) (bias : ℕ) : ∃ M, Legal S P bias M :=
  exists_subset_card_eq (Nat.min_le_right _ _)

def Blocked (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Prop :=
  ∃ v, closed G v ⊆ S

def Dominates (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) : Prop :=
  ∀ v, ∃ w ∈ closed G v, w ∈ P

lemma blocks_not_dominates {G : SimpleGraph V} [DecidableRel G.Adj]
    {S P : Finset V} (hSP : Disjoint S P) (hS : Blocked G S) :
    ¬ Dominates G P := by
  rintro hP
  obtain ⟨v,hv⟩ := hS
  obtain ⟨w,hw,hwP⟩ := hP v
  exact Finset.disjoint_left.mp hSP (hv hw) hwP

/-- True means that Staller moves next, and false means Dominator moves.
The winning certificate branches over all of Staller's legal moves and selects
one legal Dominator move at each Dominator turn. -/
inductive DomWins (G : SimpleGraph V) [DecidableRel G.Adj] (a b : ℕ) :
    Bool → Finset V → Finset V → Prop
  | won {turn S P} : Dominates G P → DomWins G a b turn S P
  | staller {S P} :
      ¬ Blocked G S →
      (∀ M, Legal S P b M → DomWins G a b false (S ∪ M) P) →
      DomWins G a b true S P
  | dominator {S P M} :
      ¬ Blocked G S → Legal S P a M →
      DomWins G a b true S (P ∪ M) → DomWins G a b false S P

lemma not_wins_blocked {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : ℕ} {turn : Bool} {S P : Finset V}
    (hSP : Disjoint S P) (hS : Blocked G S) :
    ¬ DomWins G a b turn S P := by
  intro h
  cases h with
  | won hP => exact blocks_not_dominates hSP hS hP
  | staller hn _ => exact hn hS
  | dominator hn _ _ => exact hn hS

lemma legal_staller_disjoint {S P M : Finset V} {b : ℕ}
    (hSP : Disjoint S P) (hM : Legal S P b M) :
    Disjoint (S ∪ M) P := by
  rw [disjoint_union_left]
  exact ⟨hSP, Finset.disjoint_left.mpr fun v hv => (mem_free.mp (hM.1 hv)).2⟩

lemma legal_dominator_disjoint {S P M : Finset V} {a : ℕ}
    (hSP : Disjoint S P) (hM : Legal S P a M) :
    Disjoint S (P ∪ M) := by
  rw [disjoint_union_right]
  exact ⟨hSP, Finset.disjoint_left.mpr fun v hv hvm =>
    (mem_free.mp (hM.1 hvm)).1 hv⟩

/-- Dominator's upper-bound strategy from Proposition 3(iv). -/
theorem upper {G : SimpleGraph V} [DecidableRel G.Adj] {b D : ℕ}
    (hb : 0 < b) (hlo : ∀ v, b ≤ G.degree v) (hhi : ∀ v, G.degree v ≤ D) :
    DomWins G (b*D) b true ∅ ∅ := by
  classical
  have step (k : ℕ) (S P : Finset V)
      (hfree : (Free S P).card = k) (hn : ¬Blocked G S) (hSP : Disjoint S P)
      (hguard : ∀ u ∈ S, ∀ v ∈ Free S P, ¬G.Adj u v) :
      DomWins G (b*D) b true S P := by
    induction k using Nat.strong_induction_on generalizing S P with
    | h k ih =>
        by_cases hk : k = 0
        · apply DomWins.won
          intro v
          by_contra! h
          apply hn
          refine ⟨v, ?_⟩
          intro w hw
          by_contra hwS
          have hf : w ∈ Free S P := mem_free.mpr ⟨hwS, h w hw⟩
          have := card_pos.mpr ⟨w,hf⟩
          omega
        · apply DomWins.staller hn
          intro M hM
          have hMn : 0 < M.card := by
            rw [hM.2, hfree]
            exact Nat.lt_min.mpr ⟨hb, by omega⟩
          have hMcard : M.card ≤ b := hM.2.trans_le (Nat.min_le_left _ _)
          have hMnBlock : ¬Blocked G (S ∪ M) := by
            rintro ⟨v,hv⟩
            have vc : v ∈ closed G v := (mem_closed G v v).mpr (Or.inl rfl)
            rcases mem_union.mp (hv vc) with hvS | hvM
            · apply hn
              refine ⟨v, ?_⟩
              intro w hw
              rcases mem_union.mp (hv hw) with hwS | hwM
              · exact hwS
              · rcases (mem_closed G v w).mp hw with he | ha
                · exact he.symm ▸ hvS
                · exact (hguard v hvS w (hM.1 hwM) ha).elim
            · have hcM : closed G v ⊆ M := by
                intro w hw
                rcases mem_union.mp (hv hw) with hwS | hwM
                · rcases (mem_closed G v w).mp hw with he | ha
                  · exact he ▸ hvM
                  · exact (hguard w hwS v (hM.1 hvM) ha.symm).elim
                · exact hwM
              have hc := card_le_card hcM
              rw [closed_card] at hc
              have := hlo v
              omega
          let N := (M.biUnion (G.neighborFinset ·)) ∩ Free (S ∪ M) P
          have hNsub : N ⊆ Free (S ∪ M) P := inter_subset_right
          have hNcard : N.card ≤ b*D := by
            calc
              N.card ≤ (M.biUnion (G.neighborFinset ·)).card := card_le_card inter_subset_left
              _ ≤ M.card * D := card_biUnion_le_card_mul _ _ _ (fun v _ => by
                rw [card_neighborFinset_eq_degree]
                exact hhi v)
              _ ≤ b * D := Nat.mul_le_mul_right D hMcard
          have hNc : N.card ≤ min (b*D) (Free (S ∪ M) P).card :=
            le_min hNcard (card_le_card hNsub)
          obtain ⟨L,hNL,hLF,hLc⟩ := exists_subsuperset_card_eq hNsub hNc (Nat.min_le_right _ _)
          have hL : Legal (S ∪ M) P (b*D) L := ⟨hLF,hLc⟩
          apply DomWins.dominator hMnBlock hL
          have hlt : (Free (S ∪ M) (P ∪ L)).card < k := by
            rw [← hfree]
            apply card_lt_card
            refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
            · intro v hv
              have h := mem_free.mp hv
              exact mem_free.mpr ⟨fun hS => h.1 (mem_union_left _ hS),
                fun hP => h.2 (mem_union_left _ hP)⟩
            · intro he
              obtain ⟨v,hv⟩ := card_pos.mp hMn
              have hw : v ∈ Free (S ∪ M) (P ∪ L) := he.symm ▸ hM.1 hv
              exact (mem_free.mp hw).1 (mem_union_right _ hv)
          apply ih _ hlt (S ∪ M) (P ∪ L) rfl hMnBlock
            (legal_dominator_disjoint (legal_staller_disjoint hSP hM) hL)
          intro u hu v hv ha
          have hv' : v ∈ Free (S ∪ M) P := by
            have HH := mem_free.mp hv
            exact mem_free.mpr ⟨HH.1, fun hP => HH.2 (mem_union_left _ hP)⟩
          rcases mem_union.mp hu with huS | huM
          · apply hguard u huS v _ ha
            exact mem_free.mpr ⟨fun hS => (mem_free.mp hv').1 (mem_union_left _ hS),
              (mem_free.mp hv').2⟩
          · have hvN : v ∈ N := mem_inter.mpr ⟨mem_biUnion.mpr
              ⟨u,huM,(G.mem_neighborFinset _ _).mpr ha⟩,hv'⟩
            exact (mem_free.mp hv).2 (mem_union_right _ (hNL hvN))
  apply step _ ∅ ∅ rfl
  · rintro ⟨v,hv⟩
    exact notMem_empty v (hv ((mem_closed G v v).mpr (Or.inl rfl)))
  · simp
  · simp

end DomGame

#print axioms DomGame.upper
