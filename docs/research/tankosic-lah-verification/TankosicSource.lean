import TankosicCounts

namespace TankosicSource

open TankosicWeight TankosicPaths TankosicCounts Finset

private theorem endpoint_bounds (r : ℕ) (s : List Bool) :
    r ≤ endpoint r s ∧ endpoint r s ≤ r + s.length := by
  induction s generalizing r with
  | nil => simp [endpoint]
  | cons a s ih =>
      have hs := ih (stepColumn r a)
      have ha : r ≤ stepColumn r a ∧ stepColumn r a ≤ r+1 := by
        cases a <;> simp [stepColumn]
      simp only [endpoint, List.length_cons]
      omega

/-- The weighted path sums vanish precisely outside the stated support when the
initial row is positive. This implication includes the zero-padding convention. -/
theorem row_outside {l r m k : ℕ} (h : k < r ∨ r+m < k) : row l r m k = 0 := by
  have hempty : lane r m k = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro s hs
    have hb := endpoint_bounds r s
    obtain ⟨hlen, hend⟩ := mem_lane.mp hs
    omega
  simp [row, hempty]

theorem row_positive {l r m k : ℕ} (hr : 0 < r) (hlo : r ≤ k) (hhi : k ≤ r+m) :
    0 < row l r m k := by
  have h := sum_lt_sum_of_nonempty (f := fun _ => (0 : ℚ))
    (g := fun s : List Bool => pathWeight r r s ^ l) (lane_nonempty hlo hhi)
    (fun s _ => pow_pos (pathWeight_pos r r hr s) l)
  simpa [row] using h

/-- Strict log-concavity at each positive entry, with both padding zeros
available for the endpoints. Arguments are the exponent, the first row,
the number of steps, and the column. -/
theorem strict_support {l r m k : ℕ} (hl : 0 < l) (hr : 0 < r)
    (hlo : r ≤ k) (hhi : k ≤ r+m) :
    row l r m (k-1) * row l r m (k+1) < row l r m k ^ 2 := by
  rw [pow_two]
  have hp : 0 < row l r m k := row_positive hr hlo hhi
  by_cases hleft : r < k
  · by_cases hright : k < r+m
    · exact strict_log_concavity hl hr hleft hright
    · have hz : row l r m (k+1) = 0 := row_outside (Or.inr (by omega))
      rw [hz, mul_zero]
      exact mul_pos hp hp
  · have hz : row l r m (k-1) = 0 := row_outside (Or.inl (by omega))
    rw [hz, zero_mul]
    exact mul_pos hp hp

/-- Uniqueness of the seed and recurrence in Tankosič, Theorem 4,
including the zero extension of Definition 2. Here `n` is the original row. -/
theorem matches_source {l r : ℕ} (hr : 0 < r) {T : ℕ → ℕ → ℚ}
    (seed : T r r = 1)
    (outside : ∀ n k, k < r ∨ n < k → T n k = 0)
    (recurrence : ∀ n k, r < n → r ≤ k → k ≤ n →
      T n k = ((n+k-1 : ℕ) : ℚ)^l * T (n-1) k + T (n-1) (k-1)) :
    ∀ m k, T (r+m) k = row l r m k := by
  intro m
  induction m with
  | zero =>
      intro k
      rw [Nat.add_zero, row_zero]
      by_cases hk : r = k
      · subst k
        simpa using seed
      · simpa [hk] using outside r k (by omega)
  | succ m ih =>
      intro k
      by_cases h : k < r ∨ r+(m+1) < k
      · rw [outside _ _ h, row_outside h]
      · rw [recurrence _ _ (by omega) (by omega) (by omega),
          show r+(m+1)+k-1 = r+m+k by omega,
          show r+(m+1)-1 = r+m by omega, ih, ih, row_succ (by omega)]

/-- Conjecture 9 of Aleks Žigon Tankosič for a sequence obeying Theorem 4,
stated with the original row and column and the positive support. -/
theorem conjecture9 {l r n k : ℕ} (hl : 0 < l) (hr : 0 < r)
    {T : ℕ → ℕ → ℚ}
    (seed : T r r = 1)
    (outside : ∀ n k, k < r ∨ n < k → T n k = 0)
    (recurrence : ∀ n k, r < n → r ≤ k → k ≤ n →
      T n k = ((n+k-1 : ℕ) : ℚ)^l * T (n-1) k + T (n-1) (k-1))
    (hlo : r ≤ k) (hhi : k ≤ n) :
    T n (k-1) * T n (k+1) < T n k ^ 2 := by
  have hm := matches_source hr seed outside recurrence
  rw [show n = r+(n-r) by omega, hm, hm, hm]
  exact strict_support hl hr hlo (by omega)

/-- Shankar, Eq. (3.2), evaluated literally with the stated seed (0,0) and
the zero below the support, differs from the first source entry at r=l=1. -/
theorem shankar_index_example :
    (1+0+2*1-3 : ℚ)^1 * 1 + 0 = 0 ∧ row 1 1 1 1 = 2 := by
  constructor
  · norm_num
  · have h := row_succ (l := 1) (r := 1) (m := 0) (k := 1) (by decide)
    norm_num [row_zero] at h
    exact h

/-- The printed coefficient also differs at the first positive shifted column
where it multiplies a nonzero source entry, namely (2,1) for r=l=1. -/
theorem shankar_positive_column_example :
    (2+1+2*1-3 : ℚ)^1 * row 1 1 1 2 + row 1 1 1 1 = 4 ∧
      row 1 1 2 2 = 6 := by
  have hlo := shankar_index_example.2
  have htop := row_succ (l := 1) (r := 1) (m := 0) (k := 2) (by decide)
  norm_num [row_zero] at htop
  constructor
  · norm_num [hlo, htop]
  · have h := row_succ (l := 1) (r := 1) (m := 1) (k := 2) (by decide)
    norm_num [hlo, htop] at h
    exact h

end TankosicSource

#print axioms TankosicSource.strict_support
#print axioms TankosicSource.conjecture9
#print axioms TankosicSource.shankar_index_example
#print axioms TankosicSource.shankar_positive_column_example
