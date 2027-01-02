import D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Sqrt

open D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation
open SimpleGraph

namespace PathWeights

noncomputable def weight (n t : ℕ) : ℝ :=
  if t = 0 ∨ t + 2 = n then Real.sqrt 10 else 3

theorem pathDegree {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (pathGraph n).degree i = if i.val = 0 ∨ i.val + 1 = n then 1 else 2 := by
  rw [← card_neighborFinset_eq_degree]
  by_cases hfirst : i.val = 0
  · have hf : (pathGraph n).neighborFinset i = {⟨1, by omega⟩} := by
      ext j
      simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hf, Finset.card_singleton, ite_eq_left (Or.inl hfirst)]
  by_cases hlast : i.val + 1 = n
  · have hl : (pathGraph n).neighborFinset i = {⟨i.val - 1, by omega⟩} := by
      ext j
      simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hl, Finset.card_singleton, ite_eq_left (Or.inr hlast)]
  have hi : (pathGraph n).neighborFinset i =
      {⟨i.val-1, by omega⟩, ⟨i.val+1, by omega⟩} := by
    ext j
    simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hi, ite_eq_right (not_or.mpr ⟨hfirst, hlast⟩), Finset.card_pair]
  simp only [ne_eq, Fin.ext_iff]
  omega

theorem edge_value {n : ℕ} (hn : 3 ≤ n) {i j : Fin n} (adj : i.val + 1 = j.val) :
    3 * Real.sqrt 2 * diminishedSomborMatrix (pathGraph n) i j = weight n i.val := by
  have ha : (pathGraph n).Adj i j := pathGraph_adj.mpr (Or.inl adj)
  rw [diminishedSomborMatrix, ite_eq_left ha, pathDegree hn, pathDegree hn, weight]
  have h1 : ¬i.val + 1 = n := by omega
  have h2 : ¬j.val = 0 := by omega
  simp only [h1, h2, or_false, false_or]
  by_cases h : i.val = 0
  · rw [ite_eq_left h, ite_eq_right (show ¬j.val + 1 = n by omega), ite_eq_left (Or.inl h)]
    rw [← mul_div_assoc, mul_assoc, ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  by_cases h' : i.val + 2 = n
  · rw [ite_eq_right h, ite_eq_left (show j.val + 1 = n by omega), ite_eq_left (Or.inr h')]
    rw [← mul_div_assoc, mul_assoc, ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rw [ite_eq_right h, ite_eq_right (show ¬j.val + 1 = n by omega), ite_eq_right (not_or.mpr ⟨h,h'⟩)]
  rw [← mul_div_assoc, mul_assoc, ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  norm_num
  rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 4)]
  norm_num
theorem scaled_path {n : ℕ} (hn : 3 ≤ n) :
    (3 * Real.sqrt 2) • diminishedSomborMatrix (pathGraph n) =
      Matrix.of (fun i j : Fin n =>
        if i.val+1 = j.val then weight n i.val
        else if j.val+1 = i.val then weight n j.val else 0) := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  by_cases h : i.val+1 = j.val
  · rw [ite_eq_left h]
    exact edge_value hn h
  rw [ite_eq_right h]
  by_cases h' : j.val+1 = i.val
  · rw [ite_eq_left h', ← edge_value hn h']
    unfold diminishedSomborMatrix
    rw [ite_eq_left (pathGraph_adj.mpr (.inr h')), ite_eq_left (pathGraph_adj.mpr (.inl h'))]
    rw [add_comm ((↑((pathGraph n).degree i) : ℝ)^2), add_comm (↑((pathGraph n).degree i) : ℝ)]
  rw [ite_eq_right h', diminishedSomborMatrix, ite_eq_right (mt pathGraph_adj.mp (not_or.mpr ⟨h,h'⟩)), mul_zero]

end PathWeights
