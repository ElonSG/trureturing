import Spectral5
import GraphBridge5
import PartCounts5
open SimpleGraph Matrix Polynomial
open Matrix D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation
namespace Task5

set_option maxRecDepth 3000 in
theorem from_counts (hc : Counts) : diminishedSomborEnergy G = 720 := by
  let A := diminishedSomborMatrix G
  let e : Fin 246 ≃ V246 := (@finSumFinEquiv 128 118).symm
  let φ := Matrix.reindexAlgEquiv ℝ ℝ e
  have h : A.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    simp only [Matrix.transpose_apply,A,diminishedSomborMatrix,G.adj_comm,add_comm]
  have hw : φ ((3:ℝ) • A) = W5 B := graph_bridge
  have tr (n : ℕ) : (((3:ℝ) • A)^n).trace = ((W5 B)^n).trace := by
    rw [← hw,← map_pow]
    apply Fintype.sum_equiv e
    intro i
    simp [φ,coe_reindexAlgEquiv,reindex_apply]
  obtain ⟨h2,h4,h6⟩ := moments5 B hc gram
  have hs : supp5 ((3:ℝ) • A) := by
    unfold supp5
    apply φ.injective
    rw [map_add,map_add,map_smul,map_smul,map_smul,map_pow,map_pow,map_pow,map_pow,hw]
    exact block_support B hc gram
  have e3 : ((3:ℝ) • A).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    simp only [Matrix.smul_apply,Matrix.transpose_apply,A,diminishedSomborMatrix,G.adj_comm,add_comm]
  have ha := sum_energy e3 hs ((tr 2).trans h2) ((tr 4).trans h4) ((tr 6).trans h6)
  have hdi : (3:ℝ) • A = Unitary.conjStarAlgAut ℝ _ h.eigenvectorUnitary
      (diagonal (fun i => 3 * h.eigenvalues i)) := by
    rw [show diagonal (fun i => (3:ℝ)*h.eigenvalues i) = (3:ℝ) • diagonal h.eigenvalues
      from Matrix.diagonal_smul (3:ℝ) h.eigenvalues,map_smul]
    exact congrArg (fun T => (3:ℝ) • T) h.spectral_theorem
  have eq := e3.charpoly_eq
  conv_lhs at eq =>
    rw [hdi,Unitary.conjStarAlgAut_apply,Matrix.charpoly_mul_comm,← Matrix.mul_assoc,
      Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.charpoly_diagonal]
  
  have hprod (f : Fin 246 → ℝ) :
        (∏ i, (X - C (f i))).roots = (Finset.univ : Finset (Fin 246)).val.map f := by
      rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _)]
      simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  have hr := congrArg Polynomial.roots eq
  rw [hprod,hprod] at hr
  have he := congrArg (fun s : Multiset ℝ => (s.map abs).sum) hr
  simp only [Multiset.map_map,Function.comp_def] at he
  change (∑ i, |3 * h.eigenvalues i|) = (∑ i, |e3.eigenvalues i|) at he
  simp only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3), ← Finset.mul_sum] at he
  change (∑ i, |h.eigenvalues i|) = 720
  linarith only [ha,he]

#print axioms from_counts
end Task5
