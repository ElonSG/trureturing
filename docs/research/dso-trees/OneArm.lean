import PathEnergy
namespace TwinPath
open WeightedPath Matrix Polynomial
noncomputable section

def weight (_n i : ℕ) : ℝ := if i=0 then Real.sqrt 10 else 3

def weightSquare (_n i : ℕ) : ℤ := if i=0 then 10 else 9

theorem weight_sq (n i : ℕ) : weight n i ^ 2 = (weightSquare n i : ℝ) := by
  simp only [weight,weightSquare]
  split <;> norm_num

def realBand (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := band n 0 (weight n) (weight n)
def intBand (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := band n 0 (weightSquare n) (fun _ => 1)

theorem real_hermitian (n : ℕ) : (realBand n).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  ext i j
  simp only [transpose_apply,realBand,band,of_apply]
  by_cases h : i = j
  · subst j
    simp
  by_cases h₁ : i.val+1=j.val <;> by_cases h₂ : j.val+1=i.val <;>
    simp [h,Ne.symm h,h₁,h₂]; omega

theorem char_band (n : ℕ) (u l : ℕ → ℝ) :
    (band n 0 u l).charmatrix = band n X (fun i => -C (u i)) (fun i => -C (l i)) := by
  ext i j
  by_cases h : i=j
  · subst j
    simp [band,charmatrix_apply_eq]
  rw [charmatrix_apply_ne _ _ _ h]
  simp only [band,of_apply]
  split_ifs <;> simp_all
theorem charpoly_integral (n : ℕ) :
    (realBand n).charpoly = (intBand n).charpoly.map (algebraMap ℤ ℝ) := by
  rw [← Matrix.charpoly_map]
  have he : (intBand n).map (algebraMap ℤ ℝ) =
      band n 0 (fun i => (weightSquare n i : ℝ)) (fun _ => 1) := by
    ext i j
    simp only [intBand,band,map_apply,of_apply]
    split_ifs <;> simp
  rw [he]
  unfold Matrix.charpoly realBand
  rw [char_band,char_band]
  apply band_det_eq
  intro i _
  rw [neg_mul_neg,neg_mul_neg,map_one,mul_one,← map_mul,← sq,weight_sq]

theorem eigen_integral (n : ℕ) (i : Fin n) :
    IsIntegral ℤ ((real_hermitian n).eigenvalues i) := by
  refine ⟨(intBand n).charpoly, Matrix.charpoly_monic _,?_⟩
  rw [← Polynomial.eval_map]
  rw [← charpoly_integral, (real_hermitian n).charpoly_eq, Polynomial.eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp

def edges (_n i : ℕ) : ℕ := if i = 0 then 10 else 9

theorem char_of_path (n : ℕ) :
    (realBand n).charpoly = X^(n%2) * ((reduced (edges n) 0 n).map
      (algebraMap ℤ ℝ)).comp (X^2) := by
  have he : intBand n = ZJac (edges n) 0 n := by
    unfold intBand ZJac
    congr 1
    ext i
    simp [edges,weightSquare]
  rw [charpoly_integral,he,parity_char,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_X,Polynomial.map_comp,Polynomial.map_pow,Polynomial.map_X]

theorem even0 (m : ℕ) :
    tower (edges (2*m+2)) 0 (2*m+2) = 10*9^m := by
  rw [tower_even_step]
  have aux (j k : ℕ) (hj : 0 < j) : tower (edges (2*m+2)) j (2*k) = 9^k := by
    induction k generalizing j with
    | zero => simp [tower]
    | succ k ih =>
      rw [show 2*(k+1) = 2*k+2 by omega,tower_even_step,ih (j+2) (by omega),pow_succ]
      simp [edges,hj.ne',mul_comm]
  simp [aux 2 m (by decide),edges]
theorem nonzero0 (n : ℕ) : (reduced (edges n) 0 n).coeff 0 ≠ 0 := by
  rw [abs_reduced]
  have ht (i k : ℕ) : 0 < tower (edges n) i k := by
    induction k using Nat.strong_induction_on generalizing i with
    | h k ih =>
      match k with
      | 0 => simp [tower]
      | 1 => simp [tower]
      | k+2 =>
        rw [tower]
        have hx : 0 < edges n i := by unfold edges; split <;> decide
        have hy := ih k (by omega) (i+2)
        split <;> positivity
  exact mul_ne_zero (pow_ne_zero _ (by decide)) (by exact_mod_cast (ht 0 n).ne')
theorem gram_sum (n : ℕ) :
    (realBand n ^ 2).trace = 2 * ∑ i : Fin n, if i.val+1 < n then weight n i.val ^ 2 else 0 := by
  let term (i j : Fin n) := if i.val+1=j.val then weight n i.val ^ 2 else 0
  have entry (i j : Fin n) :
      realBand n i j * realBand n j i = term i j + term j i := by
    by_cases h : i=j
    · subst j; simp [term,realBand,band]
    by_cases h₁ : i.val+1=j.val <;> by_cases h₂ : j.val+1=i.val <;>
      simp [realBand,band,h,Ne.symm h,h₁,h₂,term,sq]; omega
  have row (i : Fin n) :
      ∑ j : Fin n, term i j = if i.val+1 < n then weight n i.val ^ 2 else 0 := by
    by_cases hi : i.val+1 < n
    · rw [Finset.sum_eq_single_of_mem (⟨i.val+1,hi⟩ : Fin n) (Finset.mem_univ _)]
      · simp [term,hi]
      intro j _ hj
      exact ite_eq_right (fun h => hj (Fin.ext h.symm))
    rw [ite_eq_right hi]
    exact Finset.sum_eq_zero (fun j _ => ite_eq_right (by omega))
  simp only [sq, Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,entry,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => term j i)]
  simp_rw [row,two_mul]
  simp only [sq]

theorem trace_path (n : ℕ) (hn : 2 ≤ n) :
    (realBand n ^ 2).trace = 2 * (9*(n:ℝ)-8) := by
  rw [gram_sum]
  congr 1
  let f (i : ℕ) := if i+1<n then weight n i ^ 2 else 0
  change ∑ i : Fin n, f i.val = _
  rw [Fin.sum_univ_eq_sum_range]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 2+k=k+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ']
  have mid : (∑ i ∈ Finset.range k, f (i+1)) = ∑ _i ∈ Finset.range k, (9:ℝ) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    simp [f,weight, show i+1+1 < 2+k by omega]
    norm_num
  rw [mid,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  simp [f,weight,show 0+1<2+k by omega,show ¬ k+1+1<2+k by omega]
  ring


theorem splitTrace {n : ℕ} (hn : 2 ≤ n) :
    ∃ (m : ℕ) (s : Fin m → ℝ), (∀ i, 0 < s i) ∧
      ((reduced (edges n) 0 n).map (algebraMap ℤ ℝ) = ∏ i, (X - C (s i^2))) ∧
      (2*∑ i,s i = ∑ i,|(real_hermitian n).eigenvalues i|) ∧
      (∏ i,s i^2) = ((tower (edges n) 0 n : ℕ):ℝ) ∧
      (∑ i,s i^2) = (9*(n:ℝ)-8) := by
  obtain ⟨m,s,hs,hf,ha,hb,hc⟩ := decompose (real_hermitian n) (reduced (edges n) 0 n)
    (reduced_monic _ _ _).1 (nonzero0 n) (char_of_path n)
  refine ⟨m,s,hs,hf,ha,?_,?_⟩
  · rw [hb,abs_reduced]
    simp
  · rw [trace_path n (by omega)] at hc
    linarith only [hc]

end

theorem odd_arm {L : ℕ} (hL : 2 ≤ L) (ho : Odd L) :
    Irrational ((∑ i, |(real_hermitian L).eigenvalues i|)/(3*Real.sqrt 2)) := by
  obtain ⟨m,s,_,hf,ha,_,hsum⟩ := splitTrace hL
  rw [← ha]
  apply PathSpectrum.odd_square_sum s
  · intro i
    refine ⟨(reduced (edges L) 0 L).comp (X^2),
      (reduced_monic _ _ _).1.comp (monic_X_pow _) (by simp),?_⟩
    rw [← Polynomial.eval_map,Polynomial.map_comp,Polynomial.map_pow,map_X,
      Polynomial.eval_comp,Polynomial.eval_pow,Polynomial.eval_X,hf,Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp
  · obtain ⟨k,hk⟩ := ho
    refine ⟨9*k,?_⟩
    rw [hsum,hk]
    push_cast
    ring

#print axioms odd_arm
end TwinPath
