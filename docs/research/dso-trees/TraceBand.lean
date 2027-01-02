import PathDecomposition
import MatchPolynomial
open Matrix Polynomial
open scoped BigOperators
namespace WeightedPath
noncomputable section

def edges (n i : ℕ) : ℕ := if i = 0 ∨ i+2 = n then 10 else 9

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
    tower (edges (2*m+4)) 0 (2*m+4) = 100*9^m := by
  have he : 2*m+4 = 2*(m+1)+2 := by omega
  conv_lhs => rhs; rw [he]
  rw [tower_even_step,show 2*(m+1)=2*m+2 by omega, tail_even]
  · simp [edges]; ring
  · simp [edges,show 0+2+2*m+2=2*m+4 by omega]
  · intro j hj he
    rw [edges,ite_eq_right (by omega)]

theorem odd0 (m : ℕ) (hm : 2 ≤ m) :
    tower (edges (2*m+1)) 0 (2*m+1) = 20*9^(m-2)*(5*m+4) := by
  apply odd_tower _ hm
  intro i _
  simp [edges]

theorem nonzero0 (n : ℕ) (hn : 4 ≤ n) :
    (reduced (edges n) 0 n).coeff 0 ≠ 0 := by
  rw [abs_reduced]
  have ht : 0 < tower (edges n) 0 n := by
    rcases Nat.even_or_odd n with ⟨m,hm⟩ | ⟨m,hm⟩
    · obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show 2 ≤ m by omega)
      rw [show n = 2*a+4 by omega, even0]
      positivity
    · rw [hm,odd0 m (by omega)]
      positivity
  exact mul_ne_zero (pow_ne_zero _ (by decide)) (by exact_mod_cast ht.ne')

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

theorem trace_path (n : ℕ) (hn : 3 ≤ n) :
    (realBand n ^ 2).trace = 2 * (9*(n:ℝ)-7) := by
  rw [gram_sum]
  congr 1
  let f (i : ℕ) := if i+1<n then weight n i ^ 2 else 0
  change ∑ i : Fin n, f i.val = _
  rw [Fin.sum_univ_eq_sum_range]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 3+k = k+2+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ']
  have mid : (∑ i ∈ Finset.range k, f (i+1)) = ∑ _i ∈ Finset.range k, (9:ℝ) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    simp [f,weight, show i+1+1 < 3+k by omega, show i+1+2 ≠ 3+k by omega]
    norm_num
  rw [mid,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  simp [f,weight,show 0+1<3+k by omega,show k+1+1<3+k by omega,
    show k+1+2=3+k by omega]
  ring


theorem splitTrace {n : ℕ} (hn : 4 ≤ n) :
    ∃ (m : ℕ) (s : Fin m → ℝ), (∀ i, 0 < s i) ∧
      ((reduced (edges n) 0 n).map (algebraMap ℤ ℝ) = ∏ i, (X - C (s i^2))) ∧
      (2*∑ i,s i = ∑ i,|(real_hermitian n).eigenvalues i|) ∧
      (∏ i,s i^2) = ((tower (edges n) 0 n : ℕ):ℝ) ∧
      (∑ i,s i^2) = (9*(n:ℝ)-7) := by
  obtain ⟨m,s,hs,hf,ha,hb,hc⟩ := decompose (real_hermitian n) (reduced (edges n) 0 n)
    (reduced_monic _ _ _).1 (nonzero0 n hn) (char_of_path n)
  refine ⟨m,s,hs,hf,ha,?_,?_⟩
  · rw [hb,abs_reduced]
    simp
  · rw [trace_path n (by omega)] at hc
    linarith only [hc]

end
end WeightedPath
