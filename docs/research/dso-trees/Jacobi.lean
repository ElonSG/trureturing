import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators

open Matrix Polynomial
namespace WeightedPath
noncomputable section

variable {A : Type} [CommRing A]

def band (n : ℕ) (d : A) (u l : ℕ → A) : Matrix (Fin n) (Fin n) A :=
  of fun i j => if i = j then d else if i.val + 1 = j.val then u i.val
    else if j.val + 1 = i.val then l j.val else 0

theorem band_step (n : ℕ) (d : A) (u l : ℕ → A) :
    (band (n+2) d u l).det =
      d * (band (n+1) d (u ∘ Nat.succ) (l ∘ Nat.succ)).det -
      u 0 * l 0 * (band n d (fun i => u (i+2)) (fun i => l (i+2))).det := by
  let A₁ := band (n+2) d u l
  let D := A₁.submatrix Fin.succ (Fin.succAbove (1 : Fin (n+2)))
  have hD : D.det = l 0 * (band n d (fun i => u (i+2)) (fun i => l (i+2))).det := by
    rw [det_succ_column_zero, Finset.sum_eq_single 0]
    · have hz : (1 : Fin (n+2)).succAbove 0 = 0 :=
        (Fin.succAbove_of_castSucc_lt _ _ (by simp)).trans rfl
      have h00 : D 0 0 = l 0 := by
        simp [D,A₁,band,hz]
      have he : D.submatrix (Fin.succAbove 0) Fin.succ =
          band n d (fun i => u (i+2)) (fun i => l (i+2)) := by
        ext i j
        have h1 : (1 : Fin (n+2)).succAbove j.succ = j.succ.succ :=
          Fin.succAbove_of_le_castSucc _ _ (by change 1 ≤ j.val + 1; omega)
        simp [D,A₁,band,h1]
      rw [h00,he]
      simp
    · intro i _ hne
      have hz : (1 : Fin (n+2)).succAbove 0 = 0 :=
        (Fin.succAbove_of_castSucc_lt _ _ (by simp)).trans rfl
      have h0 : D i 0 = 0 := by
        simp [D,A₁,band,hz,show i.val ≠ 0 from fun he => hne (Fin.ext he)]
      rw [h0,mul_zero,zero_mul]
    · simp
  rw [det_succ_row_zero,Fin.sum_univ_succ,Finset.sum_eq_single 0]
  · have ha : A₁.submatrix Fin.succ (Fin.succAbove 0) =
        band (n+1) d (u ∘ Nat.succ) (l ∘ Nat.succ) := by
      ext i j
      simp [A₁,band]
    change (-1:A)^0 * A₁ 0 0 * _ + (-1:A)^1 * A₁ 0 1 * D.det = _
    have h00 : A₁ 0 0 = d := by simp [A₁,band]
    have h01 : A₁ 0 1 = u 0 := by simp [A₁,band]
    rw [ha,hD,h00,h01]
    ring
  · intro i _ hne
    have h0 : A₁ 0 i.succ = 0 := by
      simp [A₁,band, (Fin.succ_ne_zero i).symm,show i.val ≠ 0 from fun he => hne (Fin.ext he)]
    change (-1:A)^_ * A₁ 0 i.succ * _ = 0
    rw [h0,mul_zero,zero_mul]
  · simp


theorem band_comp (f : ℕ → A) (g : ℕ → A) (d : A) (n : ℕ) (k : ℕ) :
    band n d (fun i => f (i + k)) (fun i => g (i + k)) =
      band n d (f ∘ (·+k)) (g ∘ (·+k)) := rfl

/-- The determinant depends on opposite off-diagonal entries through their products. -/
theorem band_det_eq (n : ℕ) (d : A) (u l w z : ℕ → A)
    (h : ∀ i, i+1 < n → u i * l i = w i * z i) :
    (band n d u l).det = (band n d w z).det := by
  induction n using Nat.strong_induction_on generalizing u l w z with
  | h n ih =>
    obtain _ | _ | n := n
    · simp
    · rw [det_fin_one,det_fin_one]
      simp [band]
    · rw [band_step,band_step, h 0 (by omega)]
      congr 2
      · apply ih (n+1) (by omega) _ _ _ _
        intro i hi
        exact h (i+1) (by omega)
      · apply ih n (by omega) _ _ _ _
        intro i hi
        exact h (i+2) (by omega)

end
end WeightedPath
