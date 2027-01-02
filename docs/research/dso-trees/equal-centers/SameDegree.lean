import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic

namespace SameDegree
open Polynomial

/-- For a binary-normalized sum of two squares with coefficients of opposite
valuation parity, the only surviving term is the square of the primitive factor. -/
theorem primitive_binary (F A B : ℤ[X]) (j : ℕ) (h : F=A^2+2^(j+1)*B^2) :
    F.map (Int.castRingHom (ZMod 2)) = (A.map (Int.castRingHom (ZMod 2)))^2 := by
  rw [h,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,
    Polynomial.map_ofNat,show (2:(ZMod 2)[X])=0 by
      rw [show (2:(ZMod 2)[X]) = C (2:ZMod 2) by rw [map_ofNat],
        show (2:ZMod 2) = 0 by decide +kernel,map_zero],
    zero_pow (by omega),zero_mul,add_zero]

theorem odd_coeff_obstruction (F A : (ZMod 2)[X]) (n : ℕ)
    (h : F=A^2) (hn : F.coeff (2*n+1) ≠ 0) : False := by
  apply hn
  rw [h,sq,coeff_mul]
  let u := Finset.antidiagonal (2*n+1)
  change ∑ ij ∈ u, A.coeff ij.1 * A.coeff ij.2 = 0
  apply Finset.sum_involution (fun ij _ => (ij.2,ij.1))
  · intro ij _
    exact (show ∀ a b : ZMod 2, a*b+b*a=0 by decide +kernel) _ _
  · intro ij hij _
    have hi := Finset.mem_antidiagonal.mp hij
    intro he
    have hs := congrArg Prod.fst he
    dsimp at hs
    omega
  · intro ij hij
    exact Finset.mem_antidiagonal.mpr (by rw [add_comm];exact Finset.mem_antidiagonal.mp hij)
  · intro ij _;rfl


/-- Clearing odd denominators and removing the power of two in the
primitive factor leaves one of these two integral identities. -/
theorem normalized_obstruction (F A B : ℤ[X]) (j n : ℕ)
    (h : F=A^2-2^(j+1)*B^2 ∨ F=2^(j+1)*A^2-B^2)
    (hn : F.coeff (2*n+1) % 2 = 1) : False := by
  let f := Int.castRingHom (ZMod 2)
  have h2 : (2:(ZMod 2)[X])=0 := by
    rw [show (2:(ZMod 2)[X]) = C (2:ZMod 2) by rw [map_ofNat],
      show (2:ZMod 2) = 0 by decide +kernel,map_zero]
  have he : (F.map f).coeff (2*n+1) ≠ 0 := by
    rw [coeff_map]
    change ((F.coeff (2*n+1):ℤ):ZMod 2) ≠ 0
    rw [←ZMod.intCast_mod,show F.coeff (2*n+1) % ↑(2:ℕ)=1 from hn]
    decide +kernel
  rcases h with h|h
  · apply odd_coeff_obstruction _ (A.map f) n _ he
    rw [h,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,
      Polynomial.map_ofNat,h2,zero_pow (by omega),zero_mul,sub_zero]
  · apply odd_coeff_obstruction _ (B.map f) n _ he
    rw [h,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,
      Polynomial.map_ofNat,h2,zero_pow (by omega),zero_mul,zero_sub,Polynomial.map_pow]
    apply neg_eq_iff_add_eq_zero.mpr
    rw [←two_mul,h2,zero_mul]

#print axioms primitive_binary
#print axioms odd_coeff_obstruction
#print axioms normalized_obstruction
end SameDegree
