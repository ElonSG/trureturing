import Adjacent

namespace CoreThree
open Polynomial
variable {V I : Type} [Fintype V] [DecidableEq V]

private theorem cubic_local (n : ℕ) (hn : 0 < n) (a b : ℤ)
    (ha : (a:ZMod 9) = 1) (hb : (b:ZMod 9)*((3:ZMod 9)+2)^2 = 2*((3:ZMod 9)^2+4))
    (s : List ℕ) (hs : ∀ j ∈ s, n < j) :
    ∃ t : ℤ, factor n 1 a b (n::s) = 3*t ∧ (t : ZMod 3) = -1 := by
  have hb' : (b:ZMod 9) = 5 := (show ∀ x : ZMod 9, x*(3+2)^2 = 2*(3^2+4) → x = 5 by decide) _ hb
  have hf := first_arm n hn 1 s hs
  have he : (factor n 1 a b (n::s) : ZMod 9) = 6 := by
    simp [factor,ha,hb',hf.1,hf.2]
    decide
  have hr := (ZMod.intCast_eq_intCast_iff' (factor n 1 a b (n::s)) 6 9).mp he
  refine ⟨factor n 1 a b (n::s) / 3, by omega, ?_⟩
  rw [show (-1:ZMod 3) = ((2:ℤ):ZMod 3) by decide]
  exact (ZMod.intCast_eq_intCast_iff' _ 2 3).mpr (by omega)

private theorem plain_local (n : ℕ) (hn : 0 < n) (a b : ℤ)
    (ha : (a:ZMod 9) = 1) (s : List ℕ) (hs : ∀ j ∈ s, n < j) :
    (factor n 1 a b s : ZMod 3) = 1 := by
  have hf := longer n hn 1 s hs
  have he : (factor n 1 a b s : ZMod 9) = 1 := by simp [factor,ha,hf.1,hf.2]
  have hr := (ZMod.intCast_eq_intCast_iff' (factor n 1 a b s) 1 9).mp he
  rw [show (1:ZMod 3) = ((1:ℤ):ZMod 3) by decide]
  exact (ZMod.intCast_eq_intCast_iff' _ 1 3).mpr (by omega)

private theorem cubic_edge (n : ℕ) (hn : 0 < n) (w r H f : ℤ)
    (hH : (H : ZMod 9) = 1) (hf : (f : ZMod 9) = 4)
    (hw : w * num n 1 * (1+1)^2 = -H^2 *18*(1^2+1^2)*Lift.v n 1*f)
    (hr : w = 9*r) : (r:ZMod 3) = -1 := by
  rw [hr] at hw
  have he : r * num n 1 = -H^2 * Lift.v n 1 * f := by linarith
  have hv := congrArg (fun x : ℤ => (x : ZMod 9)) he
  push_cast at hv
  rw [unit_num, hH, unit_v _ _ hn, hf] at hv
  have hx : (r:ZMod 9) = 5 := by rw [show (5:ZMod 9) = -4 by decide]; simpa using hv
  have hx' := (ZMod.intCast_eq_intCast_iff' r 5 9).mp hx
  rw [show (-1:ZMod 3) = ((2:ℤ):ZMod 3) by decide]
  exact (ZMod.intCast_eq_intCast_iff' _ 2 3).mpr (by omega)

/-- Cubic centers may now be adjacent. The coefficients on internal marked edges
are -1 after normalization. The unweighted matching polynomial at one controls
the remaining residue. -/
structure Cubic (P : ℤ[X]) (n : ℕ) (S : Finset V) (arms : V → List ℕ) (I : Type) where
  J : ℤ
  U : ℤ
  K : ℕ
  H : ℤ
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
  hH : (H:ZMod 9) = 1
  ha : ∀ v, (a v:ZMod 9) = 1
  hb : ∀ v ∈ S, (b v:ZMod 9)*((3:ZMod 9)+2)^2 = 2*((3:ZMod 9)^2+4)
  hs : ∀ e, (x e+y e)%3 ≠ 0
  hw : ∀ e, w e*num n 1*(x e+y e)^2 =
    -H^2*18*(x e^2+y e^2)*Lift.v n 1*armFactors e
  hc : ∀ m ∈ M, (ends m).card = 2*m.card
  hi : ∀ m ∈ M, ends m ⊆ S → ∀ e ∈ m, x e = 1 ∧ y e = 1 ∧ (armFactors e:ZMod 9) = 4
  exact_value : (J:ℚ)*P.eval₂ (Int.castRingHom ℚ) ((num n 1:ℚ)/Lift.v n 1) =
    9^K*U*((((∏ v, factor n 1 (a v) (b v) (arms v)) +
      (∑ m ∈ M, (∏ v ∈ Finset.univ \ ends m, factor n 1 (a v) (b v) (arms v)) *
        ∏ e ∈ m, w e)) : ℤ) : ℚ)

theorem adjacent_cubic {P : ℤ[X]} {n : ℕ} {S : Finset V} {arms : V → List ℕ}
    (hn : 0 < n) (hs : IsShortest n S arms) (ho : Odd S.card) (h : Cubic P n S arms I)
    (htest : 1 + (∑ m ∈ h.M, if h.ends m ⊆ S then (-1:ZMod 3)^m.card else 0) ≠ 0) :
    ¬ CenterDegree.norm P := by
  let g := fun v => factor n 1 (h.a v) (h.b v) (arms v)
  have hx : ∀ v, ∃ t : ℤ, g v = (if v ∈ S then 3 else 1)*t ∧
      (t : ZMod 3) = if v ∈ S then -1 else 1 := by
    intro v
    by_cases hv : v ∈ S
    · obtain ⟨s, hvs, hs'⟩ := hs.1 v hv
      dsimp [g]
      rw [hvs,ite_eq_left hv,ite_eq_left hv]
      exact cubic_local n hn _ _ (h.ha v) (h.hb v hv) s hs'
    · refine ⟨g v, by simp [hv], ?_⟩
      rw [ite_eq_right hv]
      exact plain_local n hn _ _ (h.ha v) _ (hs.2 v hv)
  choose t ht hu using hx
  have hy : ∀ e, 9 ∣ h.w e := fun e => edge_coeff n 1 _ _ _ _ _ (h.hs e) (h.hw e)
  choose r hr using hy
  have herr : ∀ m ∈ h.M, h.ends m ⊆ S → ∀ e ∈ m, (r e:ZMod 3) = -1 := by
    intro m hm hms e he
    obtain ⟨hx,hy,hf⟩ := h.hi m hm hms e he
    have hw := h.hw e
    rw [hx,hy] at hw
    exact cubic_edge n hn _ _ _ _ h.hH hf hw (hr e)
  obtain ⟨k,R,hR,he⟩ := induced_matchings S h.M h.ends g h.w t r ho ht hr hu h.hc herr htest
  have ha := (ZMod.intCast_eq_intCast_iff' (num n 1) 1 9).mp (unit_num n 1)
  have hb := (ZMod.intCast_eq_intCast_iff' (Lift.v n 1) 1 9).mp (unit_v n 1 hn)
  apply Lift.evaluation (num n 1) (Lift.v n 1) h.J (h.U*R) (by omega) (by omega) h.hJ (unit_times_odd _ _ h.hU hR) (h.K+k)
  rw [h.exact_value]
  dsimp [g] at he
  rw [he,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,pow_add]
  push_cast
  ring

end CoreThree

#print axioms CoreThree.adjacent_cubic
