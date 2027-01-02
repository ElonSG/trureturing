import BranchLift

namespace CoreThree
open Polynomial
open D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation

variable {V I : Type} [Fintype V] [DecidableEq V]

/-- Exact expansion at the chosen rational parameter. The edge set of a nonempty
skeleton matching is J. The function ends gives its covered vertices. Unit
denominators have been cleared with residue one modulo nine. -/
structure Evaluation (P : ℤ[X]) (n : ℕ) (z : ℤ) (S : Finset V)
    (arms : V → List ℕ) (degree : V → ℕ) (I : Type) where
  A : ℤ
  B : ℤ
  J : ℤ
  U : ℤ
  K : ℕ
  M : Finset (Finset I)
  ends : Finset I → Finset V
  w : I → ℤ
  a : V → ℤ
  b : V → ℤ
  hA : A % 3 = 1
  hB : B % 3 = 1
  hJ : J % 3 ≠ 0
  hU : U % 3 ≠ 0
  ha : ∀ v, (a v : ZMod 9) = 1
  hb : ∀ v ∈ S, (b v : ZMod 9)*((degree v:ZMod 9)+2)^2 =
    2*((degree v:ZMod 9)^2+4)
  hw : ∀ m ∈ M, ∀ e ∈ m, 9 ∣ w e
  hc : ∀ m ∈ M, (S ∩ ends m).card ≤ m.card
  hn : ∀ m ∈ M, m.Nonempty
  exact_value : (J:ℚ)*P.eval₂ (Int.castRingHom ℚ) ((A:ℚ)/B) =
    9^K*U*((((∏ v, factor n z (a v) (b v) (arms v)) +
      (∑ m ∈ M, (∏ v ∈ Finset.univ \ ends m, factor n z (a v) (b v) (arms v)) *
        ∏ e ∈ m, w e)) : ℤ) : ℚ)

def IsShortest (n : ℕ) (S : Finset V) (arms : V → List ℕ) : Prop :=
  (∀ v ∈ S, ∃ l : List ℕ, arms v = n::l ∧ ∀ i ∈ l, n < i) ∧
  (∀ v ∉ S, ∀ i ∈ arms v, n < i)

theorem unit_times_odd (u R : ℤ) (hu : u % 3 ≠ 0)
    (hR : R % 9 = 3 ∨ R % 9 = 6) : (u*R) % 9 = 3 ∨ (u*R) % 9 = 6 := by
  have hk : u%9 = 1 ∨ u%9 = 2 ∨ u%9 = 4 ∨ u%9 = 5 ∨ u%9 = 7 ∨ u%9 = 8 := by omega
  rw [Int.mul_emod]
  rcases hk with h|h|h|h|h|h <;> rcases hR with hr|hr <;> norm_num [h,hr]

theorem obstruction {P : ℤ[X]} {n : ℕ} {z : ℤ} {S : Finset V}
    {arms : V → List ℕ} {degree : V → ℕ} (he : Evaluation P n z S arms degree I)
    (hn : 0 < n) (hz : z=1 ∨ z=4) (hs : IsShortest n S arms)
    (ho : Odd S.card)
    (hchoice : ∀ v ∈ S, ∀ b : ZMod 9, b*((degree v:ZMod 9)+2)^2 =
      2*((degree v:ZMod 9)^2+4) → (z:ZMod 9)+1-b = 3 ∨ (z:ZMod 9)+1-b = 6) :
    ¬ CenterDegree.norm P := by
  let g := fun v => factor n z (he.a v) (he.b v) (arms v)
  have hm : ∀ v ∈ S, ∃ val : ℤ, g v = 3*val ∧ val%3 ≠ 0 := by
    intro v hv
    obtain ⟨l, hl, hl'⟩ := hs.1 v hv
    dsimp [g]
    rw [hl]
    exact marked n hn z _ _ hz (he.ha v) (hchoice v hv _ (he.hb v hv)) l hl'
  have hu : ∀ v ∉ S, g v%3 ≠ 0 := fun v hv =>
    unmarked n hn z _ _ hz (he.ha v) _ (hs.2 v hv)
  obtain ⟨k,R,hR,h⟩ := odd_order_sum S he.M he.ends g he.w ho he.hw he.hc he.hn hm hu
  apply Lift.evaluation he.A he.B he.J (he.U*R) he.hA he.hB he.hJ (unit_times_odd _ _ he.hU hR) (he.K+k)
  rw [he.exact_value]
  dsimp [g] at h
  rw [h,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,pow_add]
  push_cast
  ring

/-- The unique shortest arm is incident to a center of degree divisible by three. -/
theorem unique_shortest {P : ℤ[X]} {n : ℕ} {v : V} {arms : V → List ℕ} {degree : V → ℕ}
    (hn : 0 < n) (hs : IsShortest n {v} arms) (hd : degree v % 3 = 0)
    (h : ∀ z : ℤ, z=1 ∨ z=4 → Nonempty (Evaluation P n z {v} arms degree I)) :
    ¬ CenterDegree.norm P := by
  obtain ⟨z,hz,hb⟩ := coeff_choice _ hd
  obtain ⟨he⟩ := h z hz
  apply obstruction he hn hz hs (by simp)
  intro u hu
  rw [Finset.mem_singleton.mp hu]
  exact hb

/-- All shortest arms are attached to different independent cubic centers. -/
theorem cubic_shortest {P : ℤ[X]} {n : ℕ} {S : Finset V}
    {arms : V → List ℕ} {degree : V → ℕ}
    (hn : 0 < n) (hs : IsShortest n S arms) (ho : Odd S.card)
    (hd : ∀ v ∈ S, degree v = 3) (h : Evaluation P n 1 S arms degree I) :
    ¬ CenterDegree.norm P := by
  apply obstruction h hn (Or.inl rfl) hs ho
  intro v hv
  rw [hd v hv]
  decide

theorem irrational {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ht : G.IsAcyclic) (h : (diminishedSomborMatrix G).IsHermitian)
    (D : ℕ) (hD : 0 < D) (i j : Fin N) (he : G.Adj i j) (q : ℕ)
    (hw : D ^ 2 * (G.degree i ^ 2 + G.degree j ^ 2) =
      2 * (G.degree i + G.degree j) ^ 2 * q)
    (P : ℤ[X]) (d : ℕ) (hp : P.Monic) (h0 : P.coeff 0 ≠ 0)
    (hc : (∏ i, (X - C ((D:ℝ) / Real.sqrt 2 * h.eigenvalues i))) =
      (X:ℝ[X])^d * (P.map (algebraMap ℤ ℝ)).comp (X^2))
    (s : ℤ) (hs : s ≠ 0)
    (hr : ¬ CenterDegree.norm (P.comp (C (s^2)*X))) :
    Irrational (diminishedSomborEnergy G) := by
  by_contra hx
  exact hr (MixedLift.scale_norm s hs
    (ForestTransfer.norm_form_div_sqrt G ht h hx D hD i j he q hw P d hp h0 hc))

end CoreThree

#print axioms CoreThree.unique_shortest
#print axioms CoreThree.cubic_shortest
#print axioms CoreThree.irrational
