import Mathlib

namespace ABCGeometry

open Finset SimpleGraph

/-- The source's diameter is the maximum of ordinary graph distances. -/
noncomputable def diameter {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  univ.sup (fun p : Fin n × Fin n => G.dist p.1 p.2)

theorem diameter_le_iff {n k : ℕ} {G : SimpleGraph (Fin n)} :
    diameter G ≤ k ↔ ∀ u v, G.dist u v ≤ k := by
  simp [diameter, Finset.sup_le_iff]

/-- A walk of length at most three, allowing unused steps. -/
def Near3 {V : Type*} (G : SimpleGraph V) (u v : V) : Prop :=
  ∃ x y, (u = x ∨ G.Adj u x) ∧ (x = y ∨ G.Adj x y) ∧ (y = v ∨ G.Adj y v)

private theorem extendWalk {V : Type*} {G : SimpleGraph V} {u v w : V}
    (h : u = v ∨ G.Adj u v) (p : G.Walk v w) :
    ∃ q : G.Walk u w, q.length ≤ p.length + 1 := by
  rcases h with rfl | h
  · exact ⟨p, by omega⟩
  · exact ⟨.cons h p, le_rfl⟩

theorem Near3.walk {V : Type*} {G : SimpleGraph V} {u v : V} (h : Near3 G u v) :
    ∃ p : G.Walk u v, p.length ≤ 3 := by
  obtain ⟨x,y,hx,hy,hz⟩ := h
  obtain ⟨p,hp⟩ := extendWalk hz (.nil : G.Walk v v)
  obtain ⟨q,hq⟩ := extendWalk hy p
  obtain ⟨w,hw⟩ := extendWalk hx q
  refine ⟨w, ?_⟩
  change p.length ≤ 0 + 1 at hp
  omega

theorem near3_of_walk {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (h : p.length ≤ 3) : Near3 G u v := by
  cases p with
  | nil => exact ⟨u,u,Or.inl rfl,Or.inl rfl,Or.inl rfl⟩
  | cons h₁ p =>
      cases p with
      | nil => exact ⟨v,v,Or.inr h₁,Or.inl rfl,Or.inl rfl⟩
      | cons h₂ p =>
          cases p with
          | nil => exact ⟨_,v,Or.inr h₁,Or.inr h₂,Or.inl rfl⟩
          | cons h₃ p =>
              cases p with
              | nil => exact ⟨_,_,Or.inr h₁,Or.inr h₂,Or.inr h₃⟩
              | cons _ _ => simp [Walk.length_cons] at h; omega

theorem near3_iff_dist {V : Type*} {G : SimpleGraph V} (hc : G.Connected) (u v : V) :
    Near3 G u v ↔ G.dist u v ≤ 3 := by
  constructor
  · intro hn
    obtain ⟨p,hp⟩ := hn.walk
    exact (G.dist_le p).trans hp
  · intro h
    obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist u v
    exact near3_of_walk p (hp ▸ h)

theorem allNear3 {n : ℕ} [Nonempty (Fin n)] {G : SimpleGraph (Fin n)}
    (h : ∀ u v, Near3 G u v) : G.Connected ∧ diameter G ≤ 3 := by
  constructor
  · exact { preconnected := fun u v => (h u v).walk.choose.reachable }
  · exact diameter_le_iff.mpr fun u v =>
      let ⟨p,hp⟩ := (h u v).walk
      (G.dist_le p).trans hp

def lowGraph : SimpleGraph (Fin 9) where
  Adj u v :=
    let E : List (Fin 9 × Fin 9) :=
      [(0,2),(2,3),(3,1),(0,4),(4,5),(5,1),(0,6),(6,7),(7,8),(8,1)]
    (u,v) ∈ E ∨ (v,u) ∈ E
  symm := ⟨by intro u v h; exact h.symm⟩
  loopless := ⟨by intro v; fin_cases v <;> decide⟩

instance lowDecidable : DecidableRel lowGraph.Adj := by
  intro u v
  unfold lowGraph
  infer_instance

def lowDegrees (v : Fin 9) : ℕ := if v < 2 then 3 else 2

private instance lowNearDec (u v : Fin 9) : Decidable (Near3 lowGraph u v) := by
  unfold Near3
  infer_instance

theorem low_witness : lowGraph.Connected ∧ diameter lowGraph ≤ 3 ∧
    ∀ v, lowGraph.degree v = lowDegrees v := by
  have h := allNear3 (G := lowGraph) (by decide)
  exact ⟨h.1,h.2,by decide⟩

def highGraph : SimpleGraph (Fin 8) where
  Adj u v :=
    let E : List (Fin 8 × Fin 8) :=
      [(0,1),(1,2),(2,0),(0,3),(3,4),(4,5),(5,6),(6,7),(7,0)]
    (u,v) ∈ E ∨ (v,u) ∈ E
  symm := ⟨by intro u v h; exact h.symm⟩
  loopless := ⟨by intro v; fin_cases v <;> decide⟩

instance highDecidable : DecidableRel highGraph.Adj := by
  intro u v
  unfold highGraph
  infer_instance

def highDegrees (v : Fin 8) : ℕ := if v = 0 then 4 else 2

private theorem reachableCenterHigh (v : Fin 8) : highGraph.Reachable 0 v := by
  have walk1 : highGraph.Walk 0 1 := .cons (by decide) .nil
  have walk2 : highGraph.Walk 0 2 := .cons (by decide) .nil
  have walk3 : highGraph.Walk 0 3 := .cons (by decide) .nil
  have walk4 : highGraph.Walk 0 4 := walk3.append (.cons (by decide) .nil)
  have walk5 : highGraph.Walk 0 5 := walk4.append (.cons (by decide) .nil)
  have walk7 : highGraph.Walk 0 7 := .cons (by decide) .nil
  have walk6 : highGraph.Walk 0 6 := walk7.append (.cons (by decide) .nil)
  fin_cases v
  · exact (.rfl : highGraph.Reachable 0 0)
  · exact walk1.reachable
  · exact walk2.reachable
  · exact walk3.reachable
  · exact walk4.reachable
  · exact walk5.reachable
  · exact walk6.reachable
  · exact walk7.reachable

theorem high_witness : highGraph.Connected ∧ ∀ v, highGraph.degree v = highDegrees v := by
  exact ⟨{ preconnected := fun u v => (reachableCenterHigh u).symm.trans (reachableCenterHigh v) },
    by decide⟩

end ABCGeometry

#print axioms ABCGeometry.near3_iff_dist
#print axioms ABCGeometry.low_witness
#print axioms ABCGeometry.high_witness
