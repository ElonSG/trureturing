import TreeClusters
namespace TreeEnergy
open D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation

/-- The only external input. See Ljunggren (1942), restated in
arXiv:1909.11214, p. 18, immediately before Theorem 6.7. -/
def Ljunggren : Prop :=
  ∀ x y : ℕ, x^2+1 = 2*y^4 → (x = 1 ∧ y = 1) ∨ (x = 239 ∧ y = 13)

private theorem odd_square {x : ℕ} (hx : x%2 = 1) : x^2 % 8 = 1 := by
  obtain ⟨d,rfl⟩ : ∃ d, x = 2*d+1 := ⟨x/2,by omega⟩
  rcases Nat.even_or_odd d with h|h
  · obtain ⟨a,rfl⟩ := h
    rw [show (2*(a+a)+1)^2 = 8*(2*a^2+a)+1 by ring]
    omega
  · obtain ⟨a,rfl⟩ := h
    rw [show (2*(2*a+1)+1)^2 = 8*(2*a^2+3*a+1)+1 by ring]
    omega

private theorem u_even {u y : ℕ} (h : y^2 = 2*u^4+2*u^2+1) :
    u % 2 = 0 ∧ y % 2 = 1 := by
  have hy : y%2 = 1 := by
    have h1 : y^2%2 = 1 := by rw [h]; omega
    by_contra hn
    have he : y = 2*(y/2) := by omega
    have hsq : y^2 = 4*(y/2)^2 := (congrArg (fun x : ℕ => x^2) he).trans (by simp [mul_pow])
    omega
  refine ⟨?_,hy⟩
  by_contra! hn
  have ho := odd_square (show u%2 = 1 by omega)
  have he : u^2 = 8*(u^2/8)+1 := by omega
  let t := u^2/8
  change u^2 = 8*t+1 at he
  have h' : y^2 = 8*(16*t^2+6*t)+5 := by
    rw [h,show u^4 = (u^2)^2 by ring,he]; ring
  have := odd_square hy
  omega

private theorem extract {u y : ℕ} (h : y^2 = 2*u^4+2*u^2+1) :
    ∃ a b : ℕ, a^2 = 2*b^2+1 ∧ u^2 = 2*b*(a+b) := by
  obtain ⟨he,ho⟩ := u_even h
  have hu : 2 ∣ u^2 := dvd_pow (Nat.dvd_of_mod_eq_zero he) (by decide)
  have hlow : u^2+1 ≤ y := by
    by_contra! hh
    have hmax := Nat.pow_le_pow_left (show y ≤ u^2 by omega) 2
    nlinarith only [h,hmax]
  have hhigh : y ≤ 2*u^2+1 := by
    by_contra! hh
    have hmax := Nat.pow_lt_pow_left hh (by decide : (2:ℕ) ≠ 0)
    nlinarith only [h,hmax]
  let w := (y-u^2-1)/2
  let v := 2*u^2+1-y
  have hw : y = u^2+2*w+1 := by unfold w; omega
  have hv : v+y = 2*u^2+1 := by unfold v;omega
  have hv' : 2 ∣ v := by omega
  obtain ⟨s,hs⟩ := hv'
  have hh : (2*w+1)*w = s^2 := by
    have hs' : u^2 = 2*w+2*s := by omega
    have hp : y^2 = 2*(u^2)^2+2*u^2+1 := by rw [h]; ring
    rw [hw,hs'] at hp
    nlinarith only [hp]
  have hg : (2*w+1).Coprime w := by
    apply Nat.coprime_of_dvd
    intro p hp hp1 hp2
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hp2 2)).mpr hp1)
  have hu1 : IsUnit (gcd (2*w+1) w) := by
    change IsUnit (Nat.gcd _ _)
    rw [hg.gcd_eq_one]; exact isUnit_one
  have hu2 : IsUnit (gcd w (2*w+1)) := by
    change IsUnit (Nat.gcd _ _)
    rw [hg.symm.gcd_eq_one]; exact isUnit_one
  obtain ⟨a,ha⟩ := exists_eq_pow_of_mul_eq_pow hu1 hh
  obtain ⟨b,hb⟩ := exists_eq_pow_of_mul_eq_pow hu2 ((mul_comm _ _).trans hh)
  have hab : a^2 = 2*b^2+1 := by omega
  have hsa : s = a*b := by
    have hh' : s^2 = (a*b)^2 := by rw [← hh,mul_pow,← ha,← hb]
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) hh'
  refine ⟨a,b,hab,?_⟩
  have he' : u^2 = 2*w+2*s := by omega
  rw [he',hb,hsa]
  ring

theorem cluster_nonsquare (hlj : Ljunggren) (t : ℕ) (ht : 0 < t) (ht2 : t = 2*(t/2)) :
    ¬ IsSquare (t*((t+1)^2+1)) := by
  intro h
  rw [ht2] at h
  obtain ⟨u,y,hu,hy⟩ := even_square_necessary _ h
  obtain ⟨a,b,ha,hab⟩ := extract hy
  have cp : (a+b).Coprime (2*b) := by
    apply Nat.coprime_of_dvd
    intro p hp hp' hp2
    have hmod : (a+b)^2 = 2*b*(a+b) + b^2+1 := by nlinarith only [ha]
    have hh : p ∣ (a+b)^2 := hp'.trans (dvd_pow_self _ (by decide))
    rw [hmod] at hh
    have hdiv : p ∣ b^2+1 :=
      (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hp2 (a+b))).mpr (by rwa [← add_assoc])
    rcases hp.dvd_mul.mp hp2 with hpTwo | hpb
    · have pe := ((Nat.dvd_prime Nat.prime_two).mp hpTwo).resolve_left hp.ne_one
      subst p
      have haodd : a % 2 = 1 := by
        by_contra! hn
        have h2 : a%2 = 0 := by omega
        have hh := dvd_pow_self (n:=2) a (by decide)
        have h3 := (Nat.dvd_of_mod_eq_zero h2).trans hh
        omega
      have hb : b%2 = 1 := by omega
      have h4 := odd_square hb
      have h8 := odd_square haodd
      omega
    · exact hp.not_dvd_one ((Nat.dvd_add_iff_right
        (hpb.trans (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)))).mpr hdiv)
  have hg : IsUnit (gcd (a+b) (2*b)) := by
    change IsUnit (Nat.gcd _ _)
    rw [cp.gcd_eq_one]; exact isUnit_one
  obtain ⟨v,hv⟩ := exists_eq_pow_of_mul_eq_pow hg
    ((mul_comm _ _).trans hab.symm)
  have he : (a+2*b)^2 + 1 = 2*v^4 := by
    calc
      _ = 2*(a+b)^2 := by nlinarith only [ha]
      _ = _ := by rw [hv];ring
  rcases hlj _ _ he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [h₂] at hv
    norm_num at hv
    rw [show b = 0 by omega] at hab
    rw [hab] at hu; simp at hu
    omega
  · rw [h₂] at hv
    norm_num at hv
    have hprod : u^2 = 23660 := by rw [hab,hv,show b = 70 by omega]
    rcases le_or_gt u 153 with he|he
    · have := Nat.pow_le_pow_left he 2; omega
    · have hh : 154^2 ≤ u^2 := Nat.pow_le_pow_left he 2; omega

#print axioms cluster_nonsquare

theorem all_cluster_nonsquare (hlj : Ljunggren) (t : ℕ) (ht : 0 < t) :
    ¬ IsSquare (t*((t+1)^2+1)) := by
  by_cases ho : Odd t
  · exact nonsquare_of_odd t ho
  rw [Nat.odd_iff] at ho
  exact cluster_nonsquare hlj t ht (by omega)

theorem all_star_clusters (hlj : Ljunggren) {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ht : G.IsAcyclic)
    (c u v : Fin n) (L R : Finset (Fin n)) (hL : c ∉ L) (hR : c ∉ R) (hne : u ≠ v)
    (hu : G.neighborFinset u = insert c L) (hl : ∀ i ∈ L, G.neighborFinset i = {u})
    (hv : G.neighborFinset v = insert c R) (hr : ∀ i ∈ R, G.neighborFinset i = {v})
    (t : ℕ) (hlc : L.card = t) (hrc : R.card = t) (hp : 0 < t) :
    Irrational (diminishedSomborEnergy G) :=
  star_clusters G ht c u v L R hL hR hne hu hl hv hr t hlc hrc (all_cluster_nonsquare hlj t hp)

#print axioms all_star_clusters
end TreeEnergy
