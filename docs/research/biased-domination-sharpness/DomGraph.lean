import Mathlib

namespace DomGraph

open Finset SimpleGraph

variable {b D : ℕ}

inductive Vertex (b D : ℕ)
  | root (i : Fin b)
  | child (i : Fin b) (j : Fin D)
  | tip (i : Fin b) (j : Fin D) (t : Fin (b-1))
  deriving DecidableEq, Fintype

open Vertex

def Adj : Vertex b D → Vertex b D → Prop
  | root i, child i' _ => i = i'
  | child i _, root i' => i = i'
  | child i j, tip i' j' _ => i = i' ∧ j = j'
  | tip i j _, child i' j' => i = i' ∧ j = j'
  | tip i j t, tip i' j' t' => i ≠ i' ∧ j = j' ∧ t = t'
  | _, _ => False

instance adjDecidable : DecidableRel (@Adj b D) := by
  intro u v
  cases u <;> cases v <;> unfold Adj <;> infer_instance

def graph (b D : ℕ) : SimpleGraph (Vertex b D) where
  Adj := Adj
  symm := ⟨by intro u v; cases u <;> cases v <;> simp [Adj, eq_comm]⟩
  loopless := ⟨by intro u; cases u <;> simp [Adj]⟩

instance graphDecidable : DecidableRel (graph b D).Adj := adjDecidable

def rootSet (b D : ℕ) : Finset (Vertex b D) :=
  univ.image root

def block (i : Fin b) (j : Fin D) : Finset (Vertex b D) :=
  insert (child i j) (univ.image (tip i j))

def index : Vertex b D → Option (Fin b × Fin D)
  | root _ => none
  | child i j => some (i,j)
  | tip i j _ => some (i,j)

lemma mem_block_iff (v : Vertex b D) (i : Fin b) (j : Fin D) :
    v ∈ block i j ↔ index v = some (i,j) := by
  cases v <;> simp [block, index, and_comm, Eq.comm]

lemma mem_roots_iff (v : Vertex b D) :
    v ∈ rootSet b D ↔ index v = none := by
  cases v <;> simp [rootSet, index]

lemma roots_card : (rootSet b D).card = b := by
  rw [rootSet, card_image_of_injective]
  · simp
  · intro i j h
    exact root.inj h

lemma block_card (hb : 0 < b) (i : Fin b) (j : Fin D) :
    (block i j).card = b := by
  unfold block
  rw [card_insert_of_notMem (by simp), card_image_of_injective]
  · simp
    omega
  · intro x y h
    exact (tip.inj h).2.2

lemma root_not_block (i i' : Fin b) (j : Fin D) : root i ∉ block i' j := by
  simp [mem_block_iff, index]

lemma block_closed (i : Fin b) (j : Fin D) :
    insert (child i j) ((graph b D).neighborFinset (child i j)) =
      insert (root i) (block i j) := by
  ext v
  simp only [mem_insert, SimpleGraph.mem_neighborFinset]
  cases v <;> simp [block, graph, Adj, eq_comm, and_comm]

lemma root_degree (i : Fin b) : (graph b D).degree (root i) = D := by
  have h : (graph b D).neighborFinset (root i) = univ.image (child i) := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    cases v <;> simp [graph, Adj, eq_comm]
  rw [← card_neighborFinset_eq_degree, h, card_image_of_injective]
  · simp
  · intro j k he
    exact (child.inj he).2

lemma child_degree (hb : 0 < b) (i : Fin b) (j : Fin D) :
    (graph b D).degree (child i j) = b := by
  have h := congrArg Finset.card (block_closed i j)
  rw [card_insert_of_notMem ((graph b D).notMem_neighborFinset_self _),
    card_insert_of_notMem (root_not_block i i j), card_neighborFinset_eq_degree,
    block_card hb] at h
  omega

lemma tip_degree (hb : 0 < b) (i : Fin b) (j : Fin D) (t : Fin (b-1)) :
    (graph b D).degree (tip i j t) = b := by
  classical
  have h : (graph b D).neighborFinset (tip i j t) =
      insert (child i j) ((univ.erase i).image (fun k => tip k j t)) := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    cases v <;> simp [graph, Adj, eq_comm, and_comm, and_left_comm]
  rw [← card_neighborFinset_eq_degree, h, card_insert_of_notMem (by simp),
    card_image_of_injective, card_erase_of_mem (mem_univ _)]
  · simp
    omega
  · intro x y hxy
    exact (tip.inj hxy).1

lemma graph_connected (hb : 2 ≤ b) (hD : b ≤ D) : (graph b D).Connected := by
  let i₀ : Fin b := ⟨0, by omega⟩
  let j₀ : Fin D := ⟨0, by omega⟩
  let t₀ : Fin (b-1) := ⟨0, by omega⟩
  have hr (i : Fin b) : (graph b D).Reachable (root i₀) (root i) := by
    by_cases h : i₀ = i
    · subst i
      exact Reachable.rfl
    · have hw : (graph b D).Walk (root i₀) (root i) :=
        .cons (v := child i₀ j₀) rfl
        (.cons (v := tip i₀ j₀ t₀) ⟨rfl,rfl⟩
        (.cons (v := tip i j₀ t₀) ⟨h,rfl,rfl⟩
        (.cons (v := child i j₀) ⟨rfl,rfl⟩
        (.cons (v := root i) rfl .nil))))
      exact hw.reachable
  have hv : ∀ v : Vertex b D, (graph b D).Reachable (root i₀) v := by
    intro v
    cases v with
    | root i => exact hr i
    | child i j =>
        have hw : (graph b D).Walk (root i) (child i j) := .cons (v := child i j) rfl .nil
        exact (hr i).trans hw.reachable
    | tip i j t =>
        have hw : (graph b D).Walk (root i) (tip i j t) :=
          .cons (v := child i j) rfl (.cons (v := tip i j t) ⟨rfl,rfl⟩ .nil)
        exact (hr i).trans hw.reachable
  exact { preconnected := fun u v => (hv u).symm.trans (hv v), nonempty := ⟨root i₀⟩ }

end DomGraph

#print axioms DomGraph.graph_connected
#print axioms DomGraph.tip_degree
