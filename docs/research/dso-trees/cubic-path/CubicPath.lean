import BranchData

namespace CubicPath
open Polynomial

def choice (n : ℕ) : ℤ := if n = 1 then 1 else 19
def v (n : ℕ) := Lift.v n (choice n)
def f (n : ℕ) := Lift.f n (choice n) n
def t (n : ℕ) := Lift.tail n (choice n) n
def B (n : ℕ) := 25*(1+9*v n)*f n
def A (n : ℕ) := (B n-26*v n*t n)/3

private theorem v_large (n : ℕ) (hn : 2 ≤ n) : (v n : ZMod 27) = 1 := by
  unfold v Lift.v
  push_cast
  rw [show n = n-2+2 by omega, pow_add, show (9:ZMod 27)^2=0 by decide]
  simp

theorem parameter (n : ℕ) (hn : 0 < n) :
    (B n : ZMod 9) = 5 ∧ B n - 26 * v n * t n = 3 * A n ∧
    (A n : ZMod 9) = (B n : ZMod 9) := by
  have hb : (B n : ZMod 9) = 5 := by
    have hf := (CoreThree.first_arm n hn (choice n) [] (by simp)).1
    simp [Lift.pair] at hf
    unfold B f v
    push_cast
    rw [CoreThree.unit_v _ _ hn, show (9:ZMod 9) = 0 by decide, hf]
    unfold choice
    split <;> decide
  have h : ((B n - 26*v n*t n - 3*B n:ℤ) : ZMod 27) = 0 := by
    by_cases h : n=1
    · subst n
      decide +kernel
    have hv := v_large n (by omega)
    have ht : (t n : ZMod 27) = 10 := by
      unfold t Lift.tail Lift.f
      push_cast
      rw [show 1+min n (n-1)-min n n = 0 by omega,
          show n-(n-1)=1 by omega, show n-1-n=0 by omega]
      change _ * (_ + _ * ((v n:ZMod 27)^(n-1)) * ((v n:ZMod 27) - (9 * (v n : ZMod 27))^2)) = _
      rw [hv]
      simp [choice,h]
      decide
    have hf : (f n : ZMod 27) = 20 := by
      unfold f Lift.f
      push_cast
      rw [Nat.sub_self]
      change _ + _ * ((v n:ZMod 27)^n) * ((v n:ZMod 27) - (9 * (v n : ZMod 27))^2) = _
      rw [hv]
      simp [choice,h]
      decide
    unfold B
    push_cast
    rw [hv,hf,ht]
    decide
  have h' : 27 ∣ B n - 26*v n*t n - 3*B n :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 27).mp h
  refine ⟨hb, ?_, ?_⟩
  · unfold A
    omega
  · apply (ZMod.intCast_eq_intCast_iff' _ _ 9).mpr
    unfold A
    omega

def a (n : ℕ) := 4*CoreThree.num n (choice n)*A n
def b (n : ℕ) := 4*CoreThree.num n (choice n)*B n
def β (n : ℕ) := 16*CoreThree.num n (choice n)*v n*B n^2
def δ (n : ℕ) := 15*v n*B n

theorem coefficients (n : ℕ) (hn : 0 < n) :
    (a n : ZMod 9) = 2 ∧ (β n : ZMod 9) = 4 ∧ (δ n : ZMod 9) = 3 := by
  have h := parameter n hn
  have hv : (v n:ZMod 9)=1 := CoreThree.unit_v n (choice n) hn
  unfold a β δ
  push_cast
  rw [CoreThree.unit_num, h.2.2, h.1,hv]
  decide

def path (x w : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => x
  | r+2 => x*path x w (r+1) - w*path x w r

def ends (x w d : ℤ) (r : ℕ) := path x w (r+2)-2*d*path x w (r+1)+d^2*path x w r

theorem path_residue (x w : ℤ) (hx : (x:ZMod 9) = 2) (hw : (w:ZMod 9) = 4)
    (r : ℕ) : (path x w (r+2):ZMod 9) = -(8:ZMod 9)*(path x w (r-1):ZMod 9) ∨ r = 0 := by
  cases r with
  | zero => exact Or.inr rfl
  | succ r =>
    left
    rw [path, path.eq_3 x w r]
    push_cast
    rw [hx,hw]
    ring

theorem residue (x w d : ℤ) (hx : (x:ZMod 9)=2) (hw : (w:ZMod 9)=4)
    (hd : (d:ZMod 9)=3) (k : ℕ) :
    (ends x w d (3*k) : ZMod 9) = 3 ∨ (ends x w d (3*k) : ZMod 9) = 6 := by
  have h : (path x w (3*k) : ZMod 9) = 1 ∧
      (path x w (3*k+1) : ZMod 9) = 2 ∧ (path x w (3*k+2) : ZMod 9) = 0 := by
    induction k with
    | zero =>
      simp only [path,Int.cast_one,Int.cast_sub,Int.cast_mul,hx,hw]
      decide
    | succ k ih =>
      rw [show 3*(k+1) = (3*k+1)+2 by omega]
      have hc := path_residue x w hx hw (3*k+1)
      have h₀ : (path x w (3*k+1+2) : ZMod 9) = 1 := by
        rw [hc.resolve_right (by omega),show 3*k+1-1 = 3*k by omega, ih.1]
        decide
      have h₁ : (path x w (3*k+1+2+1) : ZMod 9) = 2 := by
        rw [show 3*k+1+2+1 = 3*k+2+2 by omega, path]
        push_cast
        rw [show 3*k+2+1 = 3*k+1+2 by omega,h₀,ih.2.2,hx,hw]
        decide
      refine ⟨h₀,h₁,?_⟩
      rw [path]
      push_cast
      rw [h₁,h₀,hx,hw]
      decide
  unfold ends
  push_cast
  rw [h.1,h.2.1,h.2.2,hd]
  decide


theorem obstruction {P : ℤ[X]} (n r : ℕ) (hn : 0 < n) (hr : r % 3 = 2)
    (J U : ℤ) (hJ : J%3 ≠ 0) (hU : U%3 ≠ 0) (K : ℕ)
    (he : (J:ℚ)*P.eval₂ (Int.castRingHom ℚ)
      ((CoreThree.num n (choice n):ℚ)/v n) =
      9^K*(U:ℚ)*(ends (a n) (β n) (δ n) (r-2):ℚ)) :
    ¬ CenterDegree.norm P := by
  have ⟨ha,hb,hδ⟩ := coefficients n hn
  have h := residue _ _ _ ha hb hδ (r/3)
  have hr' : r - 2 = 3*(r/3) := by omega
  let R := ends (a n) (β n) (δ n) (r-2)
  have hR : R%9=3 ∨ R%9=6 := by
    dsimp [R]
    rw [hr']
    rcases h with h | h
    · exact Or.inl ((ZMod.intCast_eq_intCast_iff' _ 3 9).mp h)
    · exact Or.inr ((ZMod.intCast_eq_intCast_iff' _ 6 9).mp h)
  have ha := (ZMod.intCast_eq_intCast_iff' (CoreThree.num n (choice n)) 1 9).mp (CoreThree.unit_num _ _)
  have hb := (ZMod.intCast_eq_intCast_iff' (v n) 1 9).mp (CoreThree.unit_v _ _ hn)
  apply Lift.evaluation (CoreThree.num n (choice n)) (v n) J (U*R) (by omega) (by omega) hJ
    (CoreThree.unit_times_odd U R hU hR) K
  rw [he, Int.cast_mul]
  dsimp [R]
  ring

end CubicPath
#print axioms CubicPath.parameter
#print axioms CubicPath.residue
#print axioms CubicPath.obstruction
