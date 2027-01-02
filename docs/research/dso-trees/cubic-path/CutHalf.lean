import SameDegree

namespace CutHalf
open Polynomial

/-- A single negative-valuation edge of squared weight u/4 in the reflected
half-block. P omits the edge, Q removes its endpoints. The axial vertex remains
in Q and has odd diagonal c. F has had its zero roots removed and has been
multiplied by four. -/
theorem trace_obstruction (P Q F A B : ℤ[X]) (N q j : ℕ) (u c : ℤ)
    (hu : Odd u) (hc : Odd c) (hN : q + 3 ≤ N) (hp : Even (N - q))
    (hQ : Q.coeff (N-3) = -c)
    (hF : X^q*F = 4*P - C u * Q)
    (hn : F=A^2-2^(j+1)*B^2 ∨ F=2^(j+1)*A^2-B^2) : False := by
  have h := congrArg (fun p : ℤ[X] => p.coeff (N-3)) hF
  change (X^q*F).coeff (N-3) = (4*P - C u * Q).coeff (N-3) at h
  rw [show N-3 = N-3-q+q by omega, coeff_X_pow_mul, coeff_sub,
    show (4:ℤ[X]) = C 4 by norm_num, coeff_C_mul, coeff_C_mul,
    show N-3-q+q = N-3 by omega, hQ] at h
  obtain ⟨k,hk⟩ := hp
  obtain ⟨r,hr⟩ := hu
  obtain ⟨s,hs⟩ := hc
  have he : N - 3 - q = 2*(k-2)+1 := by omega
  apply SameDegree.normalized_obstruction F A B j (k-2) hn
  rw [← he,h,hr,hs]
  ring_nf
  omega

/-- The parity argument only needs a polynomial reduction of the form
X^q F ≡ c Q mod 2, where c is a unit and Q has odd trace after removing
an arbitrary number of disjoint negative-valuation edges. -/
theorem general_odd_trace (F Q : ℤ[X]) (N q t : ℕ)
    (hN : q + 2*t + 1 ≤ N) (hp : Even (N-q))
    (hQ : Q.coeff (N-2*t-1)%2 = 1)
    (he : (X^q*F).map (Int.castRingHom (ZMod 2)) = Q.map (Int.castRingHom (ZMod 2)))
    (hn : ∃ A : (ZMod 2)[X], F.map (Int.castRingHom (ZMod 2)) = A^2) : False := by
  obtain ⟨k,hk⟩ := hp
  obtain ⟨A,hA⟩ := hn
  have hh := congrArg (fun p : (ZMod 2)[X] => p.coeff (N-2*t-1)) he
  change ((X^q*F).map _).coeff (N-2*t-1) = (Q.map _).coeff (N-2*t-1) at hh
  rw [Polynomial.map_mul, Polynomial.map_pow, map_X,
    show N-2*t-1 = 2*(k-t-1)+1+q by omega, coeff_X_pow_mul,
    show 2*(k-t-1)+1+q = N-2*t-1 by omega] at hh
  apply SameDegree.odd_coeff_obstruction _ A (k-t-1) hA
  rw [hh]
  rw [coeff_map]
  change ((Q.coeff (N-2*t-1):ℤ):ZMod 2) ≠ 0
  rw [← ZMod.intCast_mod,show Q.coeff (N-2*t-1) % ↑(2:ℕ)=1 from hQ]
  decide

end CutHalf
#print axioms CutHalf.trace_obstruction
#print axioms CutHalf.general_odd_trace
