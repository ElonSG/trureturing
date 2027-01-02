import FiveCenters

open Polynomial
namespace FiveLayer

variable {V I : Type} [Fintype V] [DecidableEq V]

/-- Leading coefficient and the next coefficient after binary normalization.
The first nonzero monomial is t^l and the following coefficient is the
number of remaining odd edges modulo two. -/
theorem parity (P : (ZMod 2)[X]) (l k arm q : ℕ) (h : IsSquare P)
    (hk : 0 < k) (ha : arm = k+2) (hq : arm ≤ q)
    (h₀ : P.coeff l = 1) (h₁ : P.coeff (l+1) = ((k-1+(q-arm):ℕ):ZMod 2)) :
    Even l ∧ Odd q := by
  obtain ⟨A,hA⟩ := h
  have hz : ∀ j : ℕ, Odd j → P.coeff j = 0 := by
    intro j hj
    rw [hA,coeff_mul]
    apply Finset.sum_involution (fun ij _ => (ij.2,ij.1))
    · intro ij _
      exact (show ∀ a b : ZMod 2, a*b+b*a=0 by decide) _ _
    · intro ij hij _
      have hi := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      intro he
      have hs := congrArg Prod.fst he
      dsimp at hs
      have := Nat.odd_iff.mp hj
      omega
    · intro ij hij
      exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (by rw [add_comm]; exact Finset.HasAntidiagonal.mem_antidiagonal.mp hij)
    · intro ij _;rfl
  have hl : Even l := by
    by_contra he
    exact one_ne_zero (h₀.symm.trans (hz l (Nat.not_even_iff_odd.mp he)))
  have hh := hz (l+1) (by have := Nat.even_iff.mp hl; apply Nat.odd_iff.mpr; omega)
  rw [h₁] at hh
  have hc := (ZMod.natCast_eq_zero_iff _ 2).mp hh
  exact ⟨hl,Nat.odd_iff.mpr (by omega)⟩

theorem branching {P : ℤ[X]} (s : ℤ) (hs : s ≠ 0)
    (H : Finset V) (b a : V → ℕ) (ends : Finset I → Finset V) (S : Finset (Finset I))
    (m q : ℕ) (hodd : Odd q) (hpar : Even (Fintype.card V - H.card))
    (hall : ∀ v, (v ∈ H ↔ b v = 0) ∧ a v ≤ 3 ∧ (b v = 0 → a v = 0))
    (hb : ∀ v, b v ≤ 3)
    (hcard : ∀ J ∈ S, (ends J).card = 2*J.card)
    (hbound : ∀ J ∈ S, J.card ≤ m+(ends J \ H).card)
    (hm : 2*m ≤ H.card)
    (hcount : ¬ (5:ℕ) ∣ (S.filter (fun J => ends J ⊆ H ∧ J.card = m)).card)
    (hval : P.eval₂ (Int.castRingHom ℚ) (100*(s:ℚ)^2) =
      (100*(s:ℚ)^2)^P.natDegree *
       (((∑ J ∈ S,term b a ends J : ℤ):ℚ)/2000^(Fintype.card V))*(9/10)^q) :
    ¬ CenterDegree.norm P := by
  obtain ⟨h₁,h₂⟩ := simple_case H b a ends S m hall hb hcard hbound hm hcount
  apply obstruction s hs b a ends S _ q h₁ h₂ _ hval
  have hc := Finset.card_le_univ H
  have := Nat.even_iff.mp hpar
  have := Nat.odd_iff.mp hodd
  exact Nat.odd_iff.mpr (by omega)

end FiveLayer
#print axioms FiveLayer.parity
#print axioms FiveLayer.branching
