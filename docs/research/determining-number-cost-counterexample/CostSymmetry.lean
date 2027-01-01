import CostGraph

namespace CostSymmetry

open CostGraph CostGraph.V SimpleGraph

private def renameVertices (e : Equiv.Perm (Fin 16)) (d : Equiv.Perm (Fin 2))
    (p : Fin 16 → Equiv.Perm (Fin 2)) : V → V
  | hub => hub
  | direct t => direct (d t)
  | stem i j => stem (e i) j
  | leaf i t => leaf (e i) (p i t)

/-- Permuting branches and independently swapping their terminal leaves
preserves precisely the edges of the constructed graph. -/
def branchIso (e : Equiv.Perm (Fin 16)) (d : Equiv.Perm (Fin 2))
    (p : Fin 16 → Equiv.Perm (Fin 2)) : G ≃g G where
  toEquiv := {
    toFun := renameVertices e d p
    invFun := renameVertices e.symm d.symm (fun i => (p (e.symm i)).symm)
    left_inv := by intro x; cases x <;> simp [renameVertices]
    right_inv := by intro x; cases x <;> simp [renameVertices] }
  map_rel_iff' := by
    intro u v
    change G.Adj (renameVertices e d p u) (renameVertices e d p v) ↔ G.Adj u v
    cases u <;> cases v <;> simp [renameVertices, G, CostGraph.Adj]

@[simp] theorem iso_hub (e : Equiv.Perm (Fin 16)) (d : Equiv.Perm (Fin 2))
    (p : Fin 16 → Equiv.Perm (Fin 2)) : branchIso e d p hub = hub := rfl

@[simp] theorem iso_direct (e : Equiv.Perm (Fin 16)) (d : Equiv.Perm (Fin 2))
    (p : Fin 16 → Equiv.Perm (Fin 2)) (t : Fin 2) :
    branchIso e d p (direct t) = direct (d t) := rfl

@[simp] theorem iso_stem (e : Equiv.Perm (Fin 16)) (d : Equiv.Perm (Fin 2))
    (p : Fin 16 → Equiv.Perm (Fin 2)) (i : Fin 16) (j : Fin 4) :
    branchIso e d p (stem i j) = stem (e i) j := rfl

@[simp] theorem iso_leaf (e : Equiv.Perm (Fin 16)) (d : Equiv.Perm (Fin 2))
    (p : Fin 16 → Equiv.Perm (Fin 2)) (i : Fin 16) (t : Fin 2) :
    branchIso e d p (leaf i t) = leaf (e i) (p i t) := rfl

def leafFlip (i : Option (Fin 16)) : G ≃g G :=
  branchIso (Equiv.refl _)
    (if i = none then Equiv.swap 0 1 else Equiv.refl _)
    (fun k => if i = some k then Equiv.swap 0 1 else Equiv.refl _)

def pairVertex (i : Option (Fin 16)) (t : Fin 2) : V :=
  match i with
  | none => direct t
  | some k => leaf k t

theorem pairVertex_inj : Function.Injective (fun p : Option (Fin 16) × Fin 2 =>
    pairVertex p.1 p.2) := by
  rintro ⟨i,c⟩ ⟨j,d⟩
  cases i <;> cases j <;> simp [pairVertex]

theorem flip_same (i : Option (Fin 16)) (t : Fin 2) :
    leafFlip i (pairVertex i t) = pairVertex i (Equiv.swap 0 1 t) := by
  cases i <;> simp [pairVertex, leafFlip]

theorem flip_ne {i j : Option (Fin 16)} (h : i ≠ j) (t : Fin 2) :
    leafFlip i (pairVertex j t) = pairVertex j t := by
  cases i <;> cases j <;> simp_all [pairVertex, leafFlip]

theorem flip_hub (i : Option (Fin 16)) : leafFlip i hub = hub := by simp [leafFlip]

theorem flip_stem (i : Option (Fin 16)) (j : Fin 16) (k : Fin 4) :
    leafFlip i (stem j k) = stem j k := by simp [leafFlip]

end CostSymmetry

#print axioms CostSymmetry.branchIso
