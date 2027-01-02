import SpiderNorm

namespace Spider
open Polynomial

def step (v : ℕ × ℕ) : ℕ × ℕ := (v.2, (v.2 + 14*v.1) % 25)
def pair (n : ℕ) : ℕ × ℕ := step^[n] (1,11)
def residue (v : ℕ × ℕ) : ℕ :=
  let a := pair 0
  let b := pair 2
  let c := pair 6
  let t := a.2*b.2*c.2*v.2
  let q := a.1*b.2*c.2*v.2+a.2*b.1*c.2*v.2+
    a.2*b.2*c.1*v.2+a.2*b.2*c.2*v.1
  (t+10*q)%25

set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

theorem cycle : step^[60] (pair 28) = pair 28 := by decide +kernel
theorem base : residue (pair 28) = 20 := by decide +kernel

theorem all_arms (t : ℕ) : residue (pair (28+60*t)) = 20 := by
  have hp : pair (28+60*t) = pair 28 := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Nat.mul_succ, ←Nat.add_assoc]
      unfold pair at *
      rw [add_comm (28+60*t),Function.iterate_add_apply, ih]
      exact cycle
  rw [hp]
  exact base

private lemma not_square_five (a b : ℤ) (h : (a^2-2*b^2)%5=0) :
    a%5=0 ∧ b%5=0 := by
  let x : Fin 5 := ⟨(a%5).toNat, by omega⟩
  let y : Fin 5 := ⟨(b%5).toNat, by omega⟩
  have hxy : ((x.val:ℤ)^2-2*(y.val:ℤ)^2)%5=0 := by
    have hx : (x.val:ℤ) = a%5 := by unfold x;dsimp;omega
    have hy : (y.val:ℤ) = b%5 := by unfold y;dsimp;omega
    rw [hx,hy]
    simpa only [sq,Int.sub_emod, Int.mul_emod, Int.emod_emod] using h
  have rule : ∀ x y : Fin 5, ((x.val:ℤ)^2-2*(y.val:ℤ)^2)%5=0 →
      x.val=0 ∧ y.val=0 := by decide +kernel
  have hz := rule x y hxy
  unfold x y at hz
  dsimp at hz
  omega

theorem obstruction_one {P : ℤ[X]}
    (h : P.eval 1 % 25 = 20) :
    ¬ ∃ A B : ℤ[X], P = X^(P.natDegree%2) * A^2 - 2 * X^((P.natDegree+1)%2) * B^2 := by
  rintro ⟨A,B,he⟩
  have hz : P.eval 1 = A.eval 1 ^ 2 - 2 * B.eval 1 ^ 2 := by
    have hc := congrArg (Polynomial.eval (1:ℤ)) he
    simpa using hc
  rw [hz] at h
  have hv := not_square_five (A.eval 1) (B.eval 1) (by omega)
  obtain ⟨a,ha⟩ : 5 ∣ A.eval 1 := by omega
  obtain ⟨b,hb⟩ : 5 ∣ B.eval 1 := by omega
  rw [ha,hb] at h
  have hd : 25 ∣ (5*a)^2-2*(5*b)^2 := ⟨a^2-2*b^2, by ring⟩
  omega

theorem maximum_square (t : ℕ) : 5 * (2*(22+180*t+360*t^2)+1) = 9*(5+20*t)^2 := by ring

#print axioms all_arms
#print axioms obstruction_one
#print axioms maximum_square
end Spider
