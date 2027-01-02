import Mathlib.Data.Nat.ModEq
import TreeClusters
namespace TreeEnergy
open D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation

private theorem congruences {u y : ℕ} (h : y^2 = 2*u^4 + 2*u^2+1) : 42 ∣ u := by
  have red (m : ℕ) : (y%m)^2%m = (2*(u%m)^4+2*(u%m)^2+1)%m := by
    have hh (v : ℕ) : v%m ≡ v [MOD m] := by simp [Nat.ModEq]
    change (y%m)^2 ≡ 2*(u%m)^4+2*(u%m)^2+1 [MOD m]
    have ha := (hh y).pow 2
    rw [h] at ha
    exact ha.trans ((((hh u).pow 4).symm.mul_left 2).add (((hh u).pow 2).symm.mul_left 2) |>.add_right 1)
  have h2 : u % 2 = 0 := by
    have hf : ∀ a b : Fin 8, b.val^2%8 = (2*a.val^4+2*a.val^2+1)%8 → a.val%2=0 := by decide
    have := hf ⟨u%8,by omega⟩ ⟨y%8,by omega⟩ (red 8)
    change (u%8)%2 = 0 at this
    omega
  have h3 : u % 3 = 0 := by
    have hf : ∀ a b : Fin 3, b.val^2%3 = (2*a.val^4+2*a.val^2+1)%3 → a.val=0 := by decide
    exact hf ⟨u%3,by omega⟩ ⟨y%3,by omega⟩ (red 3)
  have h7 : u % 7 = 0 := by
    have hf : ∀ a b : Fin 7, b.val^2%7 = (2*a.val^4+2*a.val^2+1)%7 → a.val=0 := by decide
    exact hf ⟨u%7,by omega⟩ ⟨y%7,by omega⟩ (red 7)
  use u/42
  omega

theorem nonsquare_of_not_dvd3528 {t : ℕ} (ht : ¬ 3528 ∣ t) :
    ¬ IsSquare (t*((t+1)^2+1)) := by
  intro h
  by_cases e : t % 2 = 1
  · exact nonsquare_of_odd t (Nat.odd_iff.mpr e) h
  have he : t = 2*(t/2) := by omega
  rw [he] at h
  obtain ⟨u,y,h₁,h₂⟩ := even_square_necessary _ h
  obtain ⟨v,hv⟩ := congruences h₂
  apply ht
  rw [he,h₁,hv]
  use v^2
  ring

theorem bounded_star_clusters (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ht : G.IsAcyclic)
    (c u v : Fin n) (L R : Finset (Fin n)) (hL : c ∉ L) (hR : c ∉ R) (hne : u ≠ v)
    (hu : G.neighborFinset u = insert c L) (hl : ∀ i ∈ L, G.neighborFinset i = {u})
    (hv : G.neighborFinset v = insert c R) (hr : ∀ i ∈ R, G.neighborFinset i = {v})
    (t : ℕ) (hlc : L.card = t) (hrc : R.card = t) (hc : ¬ 3528 ∣ t) :
    Irrational (diminishedSomborEnergy G) :=
  star_clusters G ht c u v L R hL hR hne hu hl hv hr t hlc hrc (nonsquare_of_not_dvd3528 hc)

#print axioms bounded_star_clusters
end TreeEnergy
