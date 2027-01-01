import Family

namespace CostTrees
open SimpleGraph V

variable {r : ℕ}

theorem classify (f : (G r) ≃g (G r)) :
    ∃ (e : Equiv.Perm (Fin (2^(r+1)))) (d : Equiv.Perm (Fin 2))
      (p : Fin (2^(r+1)) → Equiv.Perm (Fin 2)), f = branchIso e d p := by
  choose E hE using image_stems f
  choose D hD using image_direct f
  have leaves (i : Fin (2^(r+1))) (t : Fin 2) :
      ∃ s, f (leaf i t) = leaf (E i) s := leaf_above f (hE i (Fin.last r)) t
  choose P hP using leaves
  have hi : Function.Injective E := by
    intro i j h
    have hz : f (stem i 0) = f (stem j 0) := by rw [hE,hE,h]
    exact (stem.inj (f.injective hz)).1
  have hd : Function.Injective D := by
    intro a b h
    have hz : f (direct a) = f (direct b) := by rw [hD,hD,h]
    exact direct.inj (f.injective hz)
  have hp (i) : Function.Injective (P i) := by
    intro a b h
    have hz : f (leaf i a) = f (leaf i b) := by rw [hP,hP,h]
    exact (leaf.inj (f.injective hz)).2
  let e := Equiv.ofBijective E ⟨hi,Finite.surjective_of_injective hi⟩
  let d := Equiv.ofBijective D ⟨hd,Finite.surjective_of_injective hd⟩
  let p := fun i => Equiv.ofBijective (P i) ⟨hp i,Finite.surjective_of_injective (hp i)⟩
  refine ⟨e,d,p,?_⟩
  ext v
  cases v with
  | hub => exact center_fixed f
  | direct t => exact hD t
  | stem i j => exact hE i j
  | leaf i t => exact hP i t

theorem representation_unique {e e' : Equiv.Perm (Fin (2^(r+1)))}
    {d d' : Equiv.Perm (Fin 2)} {p p' : Fin (2^(r+1)) → Equiv.Perm (Fin 2)}
    (h : branchIso e d p = branchIso e' d' p') : e = e' ∧ d = d' ∧ p = p' := by
  have hh (v : V r) : branchIso e d p v = branchIso e' d' p' v := by rw [h]
  refine ⟨Equiv.ext fun i => (stem.inj (hh (stem i 0))).1,Equiv.ext fun t => direct.inj (hh (direct t)),?_⟩
  exact funext fun i => Equiv.ext fun t => (leaf.inj (hh (leaf i t))).2

#print axioms classify
#print axioms representation_unique
end CostTrees
