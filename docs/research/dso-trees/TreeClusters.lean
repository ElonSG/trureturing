import TreeObstruction

namespace TreeEnergy
open Matrix Polynomial
open D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation

variable {n : ℕ}
private theorem eigen_from_vector {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (h : (diminishedSomborMatrix G).IsHermitian) (x : ℝ)
    (v : Fin n → ℝ) (hn : v ≠ 0) (hv : diminishedSomborMatrix G *ᵥ v = x • v) :
    ∃ i, h.eigenvalues i = x := by
  have hh : (diminishedSomborMatrix G).charpoly.IsRoot x := by
    rw [Polynomial.IsRoot.def,Matrix.eval_charpoly,Matrix.scalar_apply,
      ← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨v,hn,?_⟩
    ext i
    rw [Matrix.sub_mulVec,Pi.sub_apply,Matrix.mulVec_diagonal,hv]
    simp
  rw [Polynomial.IsRoot.def,h.charpoly_eq,Polynomial.eval_prod] at hh
  obtain ⟨i,_,heq⟩ := Finset.prod_eq_zero_iff.mp hh
  have hzero : x - h.eigenvalues i = 0 := by simpa using heq
  exact ⟨i,(sub_eq_zero.mp hzero).symm⟩

private theorem hermitian (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (diminishedSomborMatrix G).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  ext i j
  simp only [Matrix.transpose_apply,diminishedSomborMatrix,G.adj_comm,add_comm]


noncomputable def bunch (v : Fin n) (L : Finset (Fin n)) : Fin n → ℝ :=
  fun i => (if i = v then Real.sqrt L.card else 0) + (if i ∈ L then 1 else 0)

private theorem bunch_action (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c u : Fin n) (L : Finset (Fin n)) (hL : c ∉ L)
    (hu : G.neighborFinset u = insert c L)
    (hl : ∀ x ∈ L, G.neighborFinset x = {u}) :
    let d : ℝ := L.card + 1
    let w := Real.sqrt (d^2+1)/(d+1)
    let t := Real.sqrt ((G.degree c:ℝ)^2 + d^2)/((G.degree c:ℝ) + d)
    diminishedSomborMatrix G *ᵥ bunch u L =
      (Real.sqrt L.card * w) • bunch u L +
      (Real.sqrt L.card * t) • (fun i => if i = c then (1:ℝ) else 0) := by
  have hdu : G.degree u = L.card + 1 := by
    rw [← G.card_neighborFinset_eq_degree,hu,Finset.card_insert_of_notMem hL]
  have hdl (i) (hi : i ∈ L) : G.degree i = 1 := by
    rw [← G.card_neighborFinset_eq_degree,hl i hi]
    simp
  have had (i) : G.Adj i u ↔ i = c ∨ i ∈ L := by
    rw [G.adj_comm,← G.mem_neighborFinset,hu,Finset.mem_insert]
  have hcu : c ≠ u := fun h => G.loopless.irrefl u ((had u).mpr (Or.inl h.symm))
  have hut : u ∉ L := fun h => G.loopless.irrefl u ((had u).mpr (Or.inr h))
  intro d w t
  let A := diminishedSomborMatrix G
  have hsum (i : Fin n) : (A *ᵥ bunch u L) i =
      A i u * Real.sqrt L.card + ∑ j ∈ L, A i j := by
    simp [Matrix.mulVec,dotProduct,bunch,mul_add,Finset.sum_add_distrib,
      Finset.sum_ite_eq']
  have hleaves (i : Fin n) :
      (∑ j ∈ L, A i j) = if i = u then (L.card:ℝ) * w else 0 := by
    have eq (j) (hj : j ∈ L) : A i j = if i = u then w else 0 := by
      have ha : G.Adj i j ↔ i = u := by rw [G.adj_comm,← G.mem_neighborFinset,hl j hj]; simp
      unfold A diminishedSomborMatrix
      split
      next hi =>
        have he := ha.mp hi
        subst i
        simp [hdl j hj,hdu,d,w]
      next hi => rw [ite_eq_right (mt ha.mpr hi)]
    rw [Finset.sum_congr rfl eq,Finset.sum_ite_irrel]
    simp
  change A *ᵥ bunch u L = _
  funext i
  rw [hsum,hleaves]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,bunch]
  by_cases hi : i = c
  · subst i
    simp [A,diminishedSomborMatrix,had,hcu,hL,hdu,t,d,mul_comm]
  by_cases hi' : i = u
  · subst i
    simp [A,diminishedSomborMatrix,hut,Ne.symm hcu]
    calc
      _ = (Real.sqrt L.card)^2 * w := by rw [Real.sq_sqrt (by positivity)]
      _ = _ := by ring
  by_cases hi'' : i ∈ L
  · have hiu := hdl i hi''
    simp [A,diminishedSomborMatrix,had,hi,hi',hi'',hiu,hdu,w,d,add_comm,mul_comm]
  · simp [A,diminishedSomborMatrix,had,hi,hi',hi'']


/-- Two pendant stars with the same number of leaves contribute opposite eigenvalues.
The surrounding forest may be arbitrary and the common center may have any degree. -/
theorem star_clusters (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ht : G.IsAcyclic)
    (c u v : Fin n) (L R : Finset (Fin n)) (hL : c ∉ L) (hR : c ∉ R) (hne : u ≠ v)
    (hu : G.neighborFinset u = insert c L) (hl : ∀ i ∈ L, G.neighborFinset i = {u})
    (hv : G.neighborFinset v = insert c R) (hr : ∀ i ∈ R, G.neighborFinset i = {v})
    (t : ℕ) (hlc : L.card = t) (hrc : R.card = t)
    (hsq : ¬ IsSquare (t*((t+1)^2+1))) :
    Irrational (diminishedSomborEnergy G) := by
  have hp : 0 < t := by
    by_contra! h
    rw [show t = 0 by omega,zero_mul] at hsq
    exact hsq (by exact ⟨0,by simp⟩)
  have hdu : G.degree u = t+1 := by
    rw [← G.card_neighborFinset_eq_degree,hu,Finset.card_insert_of_notMem hL,hlc]
  have huL : u ∉ L := by
    intro h
    have hh := hl u h
    rw [← G.card_neighborFinset_eq_degree,hh,Finset.card_singleton] at hdu
    omega
  have huR : u ∉ R := by
    intro h
    have hh := hr u h
    rw [← G.card_neighborFinset_eq_degree,hh,Finset.card_singleton] at hdu
    omega
  let x := Real.sqrt t * (Real.sqrt (((t:ℝ)+1)^2+1) / ((t:ℝ)+1+1))
  have hx : 0 < x := by unfold x; positivity
  have hq : x^2 = ((t*((t+1)^2+1) / ((t:ℚ)+1+1)^2:ℚ):ℝ) := by
    unfold x
    rw [mul_pow,div_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    push_cast
    rw [mul_div_assoc]
  have hir : Irrational x := by
    have hi := irrational_sqrt_natCast_iff.mpr hsq
    have hh := hi.div_natCast (by omega : t+1+1 ≠ 0)
    rw [Nat.cast_mul,Real.sqrt_mul (by positivity),mul_div_assoc] at hh
    simpa [x] using hh
  apply irrational_of_irrational_eigenvalue_square G ht (hermitian G) _ _ hx hq hir
  apply eigen_from_vector _ _ (bunch u L - bunch v R)
  · intro he
    have hzero := congrFun he u
    simp [bunch,hne,huL,huR,hlc] at hzero
    omega
  · rw [Matrix.mulVec_sub,bunch_action G c u L hL hu hl,
      bunch_action G c v R hR hv hr,hlc,hrc,add_sub_add_right_eq_sub,smul_sub]

theorem nonsquare_of_odd (t : ℕ) (ht : Odd t) :
    ¬ IsSquare (t*((t+1)^2+1)) := by
  intro h
  obtain ⟨a,ha⟩ := h
  have cp : ((t+1)^2+1).Coprime t := by
    apply Nat.coprime_of_dvd
    intro p hp hp1 hp2
    have hh : p ∣ t*(t+2) := dvd_mul_of_dvd_left hp2 _
    rw [show (t+1)^2+1 = t*(t+2)+2 by ring] at hp1
    have he := (Nat.dvd_add_iff_right hh).mpr hp1
    have hp' : p = 2 := (Nat.dvd_prime Nat.prime_two).mp he |>.resolve_left hp.ne_one
    exact ht.not_two_dvd_nat (hp' ▸ hp2)
  have hu : IsUnit (gcd ((t+1)^2+1) t) := by
    change IsUnit (Nat.gcd _ _)
    rw [cp.gcd_eq_one]; exact isUnit_one
  obtain ⟨d,hd⟩ := exists_eq_pow_of_mul_eq_pow hu
    (show ((t+1)^2+1)*t = a^2 from (mul_comm _ _).trans (ha.trans (sq a).symm))
  rcases le_or_gt d (t+1) with hh|hh
  · have ht' := Nat.pow_le_pow_left hh 2
    omega
  · have ht' := Nat.pow_le_pow_left hh 2
    rw [Nat.succ_eq_add_one,add_sq (t+1) 1] at ht'
    omega

theorem odd_star_clusters (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ht : G.IsAcyclic)
    (c u v : Fin n) (L R : Finset (Fin n)) (hL : c ∉ L) (hR : c ∉ R) (hne : u ≠ v)
    (hu : G.neighborFinset u = insert c L) (hl : ∀ i ∈ L, G.neighborFinset i = {u})
    (hv : G.neighborFinset v = insert c R) (hr : ∀ i ∈ R, G.neighborFinset i = {v})
    (t : ℕ) (hlc : L.card = t) (hrc : R.card = t) (htodd : Odd t) :
    Irrational (diminishedSomborEnergy G) :=
  star_clusters G ht c u v L R hL hR hne hu hl hv hr t hlc hrc (nonsquare_of_odd t htodd)

#print axioms star_clusters
#print axioms odd_star_clusters

/-- For an even leaf multiplicity, a square in the criterion forces simultaneous squares. -/
theorem even_square_necessary (m : ℕ) (h : IsSquare ((2*m)*((2*m+1)^2+1))) :
    ∃ u y : ℕ, m = u^2 ∧ y^2 = 2*u^4+2*u^2+1 := by
  obtain ⟨a,ha⟩ := h
  have ha' : (2*m)*((2*m+1)^2+1) = 4*(m*(2*m^2+2*m+1)) := by ring
  have hev : 2 ∣ a := by
    have h2 : 2 ∣ a*a := by rw [← ha]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    exact (Nat.prime_two.dvd_mul.mp h2).elim id id
  obtain ⟨s,hs⟩ := hev
  have hprod : m*(2*m^2+2*m+1) = s^2 := by rw [ha',hs] at ha; nlinarith only [ha]
  have cp : (2*m^2+2*m+1).Coprime m := by
    apply Nat.coprime_of_dvd
    intro p hp hp1 hp2
    rw [show 2*m^2+2*m+1 = m*(2*m+2)+1 by ring] at hp1
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hp2 _)).mpr hp1)
  have hs1 : IsUnit (gcd (2*m^2+2*m+1) m) := by
    change IsUnit (Nat.gcd _ _)
    rw [cp.gcd_eq_one]; exact isUnit_one
  have hs2 : IsUnit (gcd m (2*m^2+2*m+1)) := by
    change IsUnit (Nat.gcd _ _)
    rw [cp.symm.gcd_eq_one]; exact isUnit_one
  obtain ⟨u,hu⟩ := exists_eq_pow_of_mul_eq_pow hs2 hprod
  obtain ⟨y,hy⟩ := exists_eq_pow_of_mul_eq_pow hs1 ((mul_comm _ _).trans hprod)
  refine ⟨u,y,hu,?_⟩
  rw [← hy,hu]
  ring

end TreeEnergy
