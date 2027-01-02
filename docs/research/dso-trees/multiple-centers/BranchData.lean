import BranchNorm

namespace CoreThree
open Polynomial
variable {V I : Type} [Fintype V] [DecidableEq V]

def num (n : ℕ) (z : ℤ) : ℤ := (1 + 9 * Lift.v n z)^2

theorem unit_v (n : ℕ) (z : ℤ) (hn : 0 < n) : (Lift.v n z : ZMod 9) = 1 := by
  unfold Lift.v
  push_cast
  rw [show (9 : ZMod 9) = 0 by decide, zero_pow hn.ne']
  simp

theorem unit_num (n : ℕ) (z : ℤ) : (num n z : ZMod 9) = 1 := by
  unfold num
  push_cast
  rw [show (9 : ZMod 9) = 0 by decide]
  simp

private theorem mod3unit (q : ℤ) (h : (q : ZMod 9) = 1) : q % 3 = 1 := by
  have he := (ZMod.intCast_eq_intCast_iff' q 1 9).mp h
  omega

theorem direct_coeff (n : ℕ) (z a H r d : ℤ) (hh : (H : ZMod 9) = 1)
    (hd : (d+1)%3 ≠ 0 ∨ r = 0)
    (ha : a * num n z * (d+1)^2 =
      H * (num n z * (d+1)^2 - 18*r*(d^2+1)*Lift.v n z))
    (ha' : r = 0 → a = H) : (a : ZMod 9) = 1 := by
  rcases hd with h | h
  · have he := congrArg (fun x : ℤ => (x : ZMod 9)) ha
    push_cast at he
    rw [unit_num, hh, show (18:ZMod 9) = 0 by decide] at he
    simp at he
    have hu : ∀ x : ZMod 9, x.val % 3 ≠ 0 → ∀ y : ZMod 9, y*x^2=x^2 → y=1 := by decide
    apply hu ((d:ZMod 9)+1) _ _ he
    rw [← Int.cast_one, ← Int.cast_add]
    have hval := ZMod.val_intCast (n := 9) (d+1)
    omega
  · rw [ha' h, hh]

theorem arm_coeff (n : ℕ) (z b H d : ℤ) (hn : 0 < n)
    (hh : (H : ZMod 9) = 1)
    (hb : b*(1+9*Lift.v n z)*(d+2)^2 = H*2*(d^2+4)*Lift.v n z) :
    (b : ZMod 9) * ((d:ZMod 9)+2)^2 = 2*((d:ZMod 9)^2+4) := by
  have he := congrArg (fun x : ℤ => (x : ZMod 9)) hb
  push_cast at he
  rw [hh, unit_v _ _ hn, show (9:ZMod 9) = 0 by decide] at he
  simpa using he

theorem edge_coeff (n : ℕ) (z w H x y F : ℤ) (hs : (x+y)%3 ≠ 0)
    (hw : w * num n z * (x+y)^2 = -H^2 *18*(x^2+y^2)*Lift.v n z*F) : 9 ∣ w := by
  have he := congrArg (fun x : ℤ => (x : ZMod 9)) hw
  push_cast at he
  rw [unit_num, show (18:ZMod 9) = 0 by decide] at he
  simp at he
  have hu : ∀ x : ZMod 9, x.val % 3 ≠ 0 → ∀ y : ZMod 9, y*x^2=0 → y=0 := by decide
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp
  apply hu ((x:ZMod 9)+y) _ _ he
  rw [← Int.cast_add]
  have hval := ZMod.val_intCast (n := 9) (x+y)
  omega

/-- Integer coefficients obtained by clearing a common denominator H ≡ 1 mod 9.
The exact_value field is the compressed skeleton matching expansion. -/
structure Raw (P : ℤ[X]) (n : ℕ) (z : ℤ) (S : Finset V)
    (arms : V → List ℕ) (degree : V → ℕ) (I : Type) where
  J : ℤ
  U : ℤ
  K : ℕ
  H : ℤ
  direct : V → ℤ
  M : Finset (Finset I)
  ends : Finset I → Finset V
  w : I → ℤ
  a : V → ℤ
  b : V → ℤ
  x : I → ℤ
  y : I → ℤ
  armFactors : I → ℤ
  hJ : J % 3 ≠ 0
  hU : U % 3 ≠ 0
  hH : (H : ZMod 9) = 1
  hd : ∀ v, ((degree v:ℤ)+1)%3 ≠ 0 ∨ direct v = 0
  ha : ∀ v, a v*num n z*((degree v:ℤ)+1)^2 =
    H*(num n z*((degree v:ℤ)+1)^2 - 18*direct v*((degree v:ℤ)^2+1)*Lift.v n z)
  ha' : ∀ v, direct v = 0 → a v = H
  hb : ∀ v ∈ S, b v*(1+9*Lift.v n z)*((degree v:ℤ)+2)^2 =
    H*2*((degree v:ℤ)^2+4)*Lift.v n z
  hs : ∀ e, (x e+y e)%3 ≠ 0
  hw : ∀ e, w e*num n z*(x e+y e)^2 =
    -H^2*18*(x e^2+y e^2)*Lift.v n z*armFactors e
  hc : ∀ m ∈ M, (S ∩ ends m).card ≤ m.card
  hn : ∀ m ∈ M, m.Nonempty
  exact_value : (J:ℚ)*P.eval₂ (Int.castRingHom ℚ) ((num n z:ℚ)/Lift.v n z) =
    9^K*U*((((∏ v, factor n z (a v) (b v) (arms v)) +
      (∑ m ∈ M, (∏ v ∈ Finset.univ \ ends m, factor n z (a v) (b v) (arms v)) *
        ∏ e ∈ m, w e)) : ℤ) : ℚ)

def reduce {P : ℤ[X]} {n : ℕ} {z : ℤ} {S : Finset V}
    {arms : V → List ℕ} {degree : V → ℕ}
    (hn : 0 < n) (r : Raw P n z S arms degree I) :
    Evaluation P n z S arms degree I where
  A := num n z
  B := Lift.v n z
  J := r.J
  U := r.U
  K := r.K
  M := r.M
  ends := r.ends
  w := r.w
  a := r.a
  b := r.b
  hA := mod3unit _ (unit_num n z)
  hB := mod3unit _ (unit_v n z hn)
  hJ := r.hJ
  hU := r.hU
  ha := fun v => direct_coeff n z _ _ _ _ r.hH (r.hd v) (r.ha v) (r.ha' v)
  hb := fun v hv => by
    have h := arm_coeff n z _ _ _ hn r.hH (r.hb v hv)
    simpa using h
  hw := fun _ _ e _ => edge_coeff n z _ _ _ _ _ (r.hs e) (r.hw e)
  hc := r.hc
  hn := r.hn
  exact_value := r.exact_value

theorem multi_center {P : ℤ[X]} {n : ℕ} {S : Finset V}
    {arms : V → List ℕ} {degree : V → ℕ}
    (hn : 0 < n) (hs : IsShortest n S arms) (ho : Odd S.card)
    (hd : ∀ v ∈ S, degree v = 3) (h : Raw P n 1 S arms degree I) :
    ¬ CenterDegree.norm P := cubic_shortest hn hs ho hd (reduce hn h)

theorem one_center {P : ℤ[X]} {n : ℕ} {v : V} {arms : V → List ℕ} {degree : V → ℕ}
    (hn : 0 < n) (hs : IsShortest n {v} arms) (hd : degree v % 3 = 0)
    (h : ∀ z : ℤ, z=1 ∨ z=4 → Nonempty (Raw P n z {v} arms degree I)) :
    ¬ CenterDegree.norm P := by
  apply unique_shortest hn hs hd (I := I)
  intro z hz
  obtain ⟨r⟩ := h z hz
  exact ⟨reduce hn r⟩

end CoreThree
#print axioms CoreThree.multi_center
#print axioms CoreThree.one_center
