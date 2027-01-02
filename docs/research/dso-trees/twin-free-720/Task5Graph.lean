import D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation
import Mathlib.Combinatorics.SimpleGraph.Finite

set_option autoImplicit false

namespace Task5

/-- Dot product of two seven-bit vectors over the field of two elements. -/
def dot (p d : ℕ) : ℕ :=
  let z := p &&& d
  (z ^^^ (z >>> 1) ^^^ (z >>> 2) ^^^ (z >>> 3) ^^^ (z >>> 4) ^^^ (z >>> 5) ^^^ (z >>> 6)) &&& 1

/-- The two columns for one of the three two-dimensional quotient spaces,
with a graph of multiplication by c in the field of eight elements. -/
def generators (d : ℕ) : ℕ × ℕ :=
  let c := (d-1)%8
  let j := (d-1)/8
  let v := if j=0 then 8 else if j=1 then 32 else 40
  let u := if c < 4 then 2*c else (2*c%8) ^^^ 3
  (v+c, 2*v+u)

def label (p d : ℕ) : ℕ :=
  if d = 0 then p%8
  else if d < 25 then
    let z := generators d
    dot p z.1 + 2 * dot p z.2
  else dot p (d-24)

def first (d : ℕ) : ℕ :=
  if d = 0 then 128 else if d < 25 then 136+4*(d-1) else 232+2*(d-25)

def direction (b : ℕ) : ℕ :=
  if b < 136 then 0 else if b < 232 then 1+(b-136)/4 else 25+(b-232)/2

def inBlock (p b : ℕ) : Bool := (first (direction b) + label p (direction b) == b)

def G : SimpleGraph (Fin 246) where
  Adj i j := (i.val < 128 ∧ 128 ≤ j.val ∧ inBlock i.val j.val = true) ∨
    (j.val < 128 ∧ 128 ≤ i.val ∧ inBlock j.val i.val = true)
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun i h => by rcases h with ⟨h,k,_⟩|⟨h,k,_⟩ <;> omega⟩

instance : DecidableRel G.Adj := fun i j =>
  inferInstanceAs (Decidable ((i.val < 128 ∧ 128 ≤ j.val ∧ inBlock i.val j.val = true) ∨
    (j.val < 128 ∧ 128 ≤ i.val ∧ inBlock j.val i.val = true)))

end Task5
