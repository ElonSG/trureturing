import TenGraph
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation.Ten
open Matrix Polynomial
noncomputable section

private theorem char_smul_real {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h : A.IsHermitian) (r : ℝ) :
    (r • A).charpoly = ∏ i, (X - C (r * h.eigenvalues i)) := by
  conv_lhs =>
    rw [h.spectral_theorem,← map_smul,Unitary.conjStarAlgAut_apply,
      Matrix.charpoly_mul_comm,← Matrix.mul_assoc]
  simp [← Matrix.diagonal_smul, Matrix.charpoly_diagonal]

private def s := Real.sqrt 17

private def C8 : Matrix Side Side ℝ :=
  !![4, 4, 0, 0, s;
    4, 0, 0, 4, s;
    0, 0, 4, 4, s;
    0, 4, 4, 0, s;
    s, s, s, s, 4]

private theorem scaled_block : (4 * Real.sqrt 2) • B = C8 := by
  have ha : 4 * Real.sqrt 2 * a = 4 := by
    unfold a
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hb : 4 * Real.sqrt 2 * b = s := by
    unfold b s
    rw [show (34:ℝ)=2*17 by norm_num, Real.sqrt_mul (by norm_num)]
    have ht := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    linear_combination (Real.sqrt 17 / 2) * ht
  ext i j
  fin_cases i <;> fin_cases j <;> simp [B,C8,ha,hb,Matrix.smul_apply]

private def C2s : Matrix Side Side ℝ :=
  !![49, 33, 17, 33, 12 * s;
    33, 49, 33, 17, 12 * s;
    17, 33, 49, 33, 12 * s;
    33, 17, 33, 49, 12 * s;
    12 * s, 12 * s, 12 * s, 12 * s, 84]

private def C4s : Matrix Side Side ℝ :=
  !![7316, 6804, 6292, 6804, 2592 * s;
    6804, 7316, 6804, 6292, 2592 * s;
    6292, 6804, 7316, 6804, 2592 * s;
    6804, 6292, 6804, 7316, 2592 * s;
    2592 * s, 2592 * s, 2592 * s, 2592 * s, 16848]

private def C6s : Matrix Side Side ℝ :=
  !![1443280, 1426896, 1410512, 1426896, 544320 * s;
    1426896, 1443280, 1426896, 1410512, 544320 * s;
    1410512, 1426896, 1443280, 1426896, 544320 * s;
    1426896, 1410512, 1426896, 1443280, 544320 * s;
    544320 * s, 544320 * s, 544320 * s, 544320 * s, 3530304]

private def C8s : Matrix Side Side ℝ :=
  !![299915840, 299391552, 298867264, 299391552, 114213888 * s;
    299391552, 299915840, 299391552, 298867264, 114213888 * s;
    298867264, 299391552, 299915840, 299391552, 114213888 * s;
    299391552, 298867264, 299391552, 299915840, 114213888 * s;
    114213888 * s, 114213888 * s, 114213888 * s, 114213888 * s, 740710656]


private theorem product_cert :
    C8 * C8 = C2s ∧ C2s * C2s = C4s ∧
    C4s * C2s = C6s ∧ C4s * C4s = C8s := by
  have ht : s * s = 17 := by rw [← sq]; exact Real.sq_sqrt (by norm_num)
  set_option maxHeartbeats 2500000 in
    refine ⟨?_,?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply,Fin.sum_univ_succ,C8,C2s,C4s,C6s,C8s,Side] <;>
      ring_nf <;> simp only [show s^2 = 17 by rw [sq]; exact ht] <;> ring

private def scaledGraph : Matrix Node Node ℝ := fromBlocks 0 C8 C8 0
private def dbl (U : Matrix Side Side ℝ) : Matrix Node Node ℝ :=
  fromBlocks U 0 0 U

private theorem double_mul (U V : Matrix Side Side ℝ) :
    dbl U * dbl V = dbl (U * V) := by
  simp [dbl, fromBlocks_multiply]

private theorem four_moments :
    scaledGraph^2 = dbl C2s ∧ scaledGraph^4 = dbl C4s ∧
    scaledGraph^6 = dbl C6s ∧ scaledGraph^8 = dbl C8s := by
  obtain ⟨p,q,r,t⟩ := product_cert
  have h2 : scaledGraph^2 = dbl C2s := by
    simp [scaledGraph, dbl, sq, fromBlocks_multiply, p]
  have h4 : scaledGraph^4 = dbl C4s := by rw [show 4=2+2 by rfl,pow_add,h2,double_mul,q]
  exact ⟨h2,h4,by rw [show 6=4+2 by rfl,pow_add,h4,h2,double_mul,r],
    by rw [show 8=4+4 by rfl,pow_add,h4,double_mul,t]⟩

/-- Cayley certificate for the scaled weighted matrix, in even powers. -/
private def cert {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℝ) : Prop :=
  U^8 + (8208 : ℝ) • U^4 = (248 : ℝ) • U^6 + (41472 : ℝ) • U^2

private theorem gram_cert :
    C8s + (8208 : ℝ) • C4s = (248 : ℝ) • C6s + (41472 : ℝ) • C2s := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [C8s,C2s,C4s,C6s,Matrix.smul_apply] <;> ring

private theorem scale_cert : cert scaledGraph := by
  obtain ⟨h2,h4,h6,h8⟩ := four_moments
  unfold cert
  rw [h2,h4,h6,h8]
  ext i j
  have z (i j : Side) := congrFun (congrFun gram_cert i) j
  cases i <;> cases j <;> simp [dbl,Matrix.smul_apply]
  · rename_i i j
    simpa only [Matrix.add_apply, Matrix.smul_apply,smul_eq_mul] using z i j
  · rename_i i j
    simpa only [Matrix.add_apply, Matrix.smul_apply,smul_eq_mul] using z i j

private theorem block_trace (D : Matrix Side Side ℝ) :
    (dbl D).trace = 2 * D.trace := by
  simp [trace,dbl,Fintype.sum_sum_type,two_mul]

private theorem cert_traces : (scaledGraph^2).trace = 560 ∧
    (scaledGraph^4).trace = 92224 ∧ (scaledGraph^6).trace = 18606848 := by
  obtain ⟨h2,h4,h6,_⟩ := four_moments
  rw [h2,h4,h6,block_trace,block_trace,block_trace]
  norm_num [trace,diag_apply,Side,Fin.sum_univ_succ,C2s,C4s,C6s]

/-- On this spectrum the absolute value is a polynomial in the square. -/
private theorem cert_abs (x : ℝ)
    (h : x^8 + 8208*x^4 = 248*x^6 + 41472*x^2) :
    17712 * Real.sqrt 2 * |x| = x^6 - 257*x^4 + 11628*x^2 := by
  have hz : x^2 * (x^2-32) * (x^4 - 216*x^2 + 1296) = 0 := by
    linarith only [h]
  have sqr : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have nn := Real.sqrt_nonneg 2
  have av := sq_abs x
  rcases mul_eq_zero.mp hz with hf|hf
  · rcases mul_eq_zero.mp hf with hx|hx
    · rw [pow_eq_zero_iff (by decide : 2 ≠ 0)] at hx
      simp [hx]
    · have hh := sub_eq_zero.mp hx
      have hr : |x| = 4*Real.sqrt 2 := by
        nlinarith [abs_nonneg x]
      rw [hr,show x^6 = (x^2)^3 by ring,show x^4 = (x^2)^2 by ring,hh]
      linear_combination 70848 * sqr
  · have hr : 12 * Real.sqrt 2 * |x| = x^2 + 36 := by
      apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow,mul_pow,av,sqr]
      linear_combination -hf
    linear_combination 1476 * hr - (x^2-41) * hf

private theorem sum_abs {A : Matrix (Fin 10) (Fin 10) ℝ} (h : A.IsHermitian)
    (hr : cert A) (h2 : (A^2).trace = 560) (h4 : (A^4).trace = 92224)
    (h6 : (A^6).trace = 18606848) :
    ∑ i, |h.eigenvalues i| = 40 * Real.sqrt 2 := by
  let U := h.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℝ _ U
  have he : A = φ (diagonal h.eigenvalues) := h.spectral_theorem
  have htr (r : ℕ) : (A^r).trace = ∑ i, h.eigenvalues i ^ r := by
    conv_lhs => rw [he, ← map_pow, Matrix.diagonal_pow]
    change (Unitary.conjStarAlgAut ℝ _ U _).trace = _
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
      Unitary.coe_star_mul_self,Matrix.one_mul,Matrix.trace_diagonal]
    rfl
  have hd : cert (diagonal h.eigenvalues) := by
    unfold cert
    apply φ.toAlgEquiv.injective
    simp only [map_add,map_smul,map_pow,show φ.toAlgEquiv (diagonal h.eigenvalues) = A from he.symm]
    exact hr
  have point (i : Fin 10) : 17712 * Real.sqrt 2 * |h.eigenvalues i| =
      h.eigenvalues i^6 - 257*h.eigenvalues i^4 + 11628*h.eigenvalues i^2 := by
    apply cert_abs
    unfold cert at hd
    simp only [Matrix.diagonal_pow,← Matrix.diagonal_smul,Matrix.diagonal_add] at hd
    exact congrFun (Matrix.diagonal_injective hd) i
  have hall := Finset.sum_congr (show (Finset.univ : Finset (Fin 10)) = Finset.univ from rfl) (fun i _ => point i)
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← Finset.mul_sum,← htr 2,← htr 4,← htr 6,h2,h4,h6] at hall
  apply mul_left_cancel₀ (show 17712 * Real.sqrt 2 ≠ 0 by positivity)
  rw [hall]
  linear_combination -708480 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private theorem scaled_reindex {A : Matrix (Fin 10) (Fin 10) ℝ}
    (h : A.IsHermitian) (hw : A.submatrix e10.symm e10.symm = scaledGraph) :
    ∑ i, |h.eigenvalues i| = 40 * Real.sqrt 2 := by
  let φ := Matrix.reindexAlgEquiv ℝ ℝ e10
  have hw' : φ A = scaledGraph := hw
  have ht (r : ℕ) : (A^r).trace = (scaledGraph^r).trace := by
    rw [← hw', ← map_pow]
    apply Fintype.sum_equiv e10
    intro i
    simp [φ,coe_reindexAlgEquiv,reindex_apply]
  obtain ⟨t2,t4,t6⟩ := cert_traces
  apply sum_abs h _ ((ht 2).trans t2) ((ht 4).trans t4) ((ht 6).trans t6)
  unfold cert
  apply φ.injective
  simp only [map_add,map_smul,map_pow,hw']
  exact scale_cert

private theorem matrix_scale :
    ((4 * Real.sqrt 2) • diminishedSomborMatrix G).submatrix e10.symm e10.symm =
      scaledGraph := by
  have hh : ∀ i j, 4 * Real.sqrt 2 * B i j = C8 i j :=
    fun i j => congrFun (congrFun scaled_block i) j
  ext i j
  change (4 * Real.sqrt 2) * ((diminishedSomborMatrix G).submatrix e10.symm e10.symm) i j = _
  rw [entries]
  cases i <;> cases j <;> simp [scaledGraph,hh]

theorem energy_ten : diminishedSomborEnergy G = 10 := by
  let r : ℝ := 4 * Real.sqrt 2
  have h : (diminishedSomborMatrix G).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    simp only [Matrix.transpose_apply,diminishedSomborMatrix,G.adj_comm,add_comm]
  have hs : (r • diminishedSomborMatrix G).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    change (r • diminishedSomborMatrix G)ᵀ = r • diminishedSomborMatrix G
    rw [Matrix.transpose_smul]

    rw [Matrix.isHermitian_iff_isSymm] at h
    exact congrArg (fun m => r • m) (show (diminishedSomborMatrix G)ᵀ = _ from h)

  have hz := scaled_reindex hs matrix_scale

  have hchar := char_smul_real h r
  rw [hs.charpoly_eq] at hchar
  have roots_of (f : Fin 10 → ℝ) :
      (∏ i, (X - C (f i))).roots = (Finset.univ : Finset (Fin 10)).val.map f := by
    rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _)]
    simp
  have hr := congrArg Polynomial.roots hchar
  rw [roots_of,roots_of] at hr
  have ha := congrArg (fun S : Multiset ℝ => (S.map abs).sum) hr
  simp only [Multiset.map_map,Function.comp_def] at ha
  change (∑ i, |hs.eigenvalues i|) = (∑ i, |r * h.eigenvalues i|) at ha
  simp only [abs_mul,abs_of_nonneg (by unfold r; positivity : 0 ≤ r),← Finset.mul_sum] at ha
  have ht : r * diminishedSomborEnergy G = 40 * Real.sqrt 2 := ha.symm.trans hz
  exact mul_left_cancel₀ (show r ≠ 0 by unfold r; positivity)
    (ht.trans (by dsimp [r]; ring))

theorem order_ten_witness :
    ∃ H : SimpleGraph (Fin 10), ∃ _ : DecidableRel H.Adj, H.Connected ∧
      (∃ i j, H.Adj i j) ∧ diminishedSomborEnergy H = (↑(10 : ℤ) : ℝ) := by
  exact ⟨G, inferInstance, connected, has_edge, by exact_mod_cast energy_ten⟩

#print axioms order_ten_witness
end
end D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation.Ten
