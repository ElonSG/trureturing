import Norm

namespace Threshold

theorem computedExponents (b : ℕ) (h : b=6 ∨ b=10) :
    total 5 ([(2,3),(2,4),(5,7),(5,7),(6,8)] ++ List.replicate 8626 (5,b)) [] =
      163971 := by
  rcases h with rfl|rfl
  all_goals rw [total,List.map_append,List.sum_append,List.map_replicate,List.sum_replicate]
  all_goals decide +kernel

/-- The earlier mixed-leaf polynomial after omitting terms with coefficient 0. -/
theorem oldPolynomial (y : ZMod 5) :
    (2-y)^8626 + (4314 : ZMod 5)*(1-y)*(2-y)^8625 = (2-y)^8625 := by
  rw [show 8626=8625+1 by decide,pow_succ,show (4314:ZMod 5) = -1 by decide]
  rw [mul_comm ((2-y)^8625) (2-y),← add_mul,show (2-y) + (-1)*(1-y) = 1 by ring,one_mul]

theorem newPolynomial (y : ZMod 5) :
    (4315 : ZMod 5)*(1-y)^8626=0 := by
  rw [show (4315:ZMod 5)=0 by decide, zero_mul]

theorem exampleObstruction (c d : ℤ) (hc : ¬ 3 ∣ c) (hd : ¬ 3 ∣ d) (x y : ℚ)
    (he : x^2-2*y^2=(3:ℚ)^163971*c/d) : False := by
  have h : (d:ℚ) ≠ 0 := by
    have h0 : d ≠ 0 := by intro hz; exact hd (hz ▸ dvd_zero 3)
    exact_mod_cast h0
  apply no_norm 163971 (by decide) (c*d)
    (fun he => (prime3.dvd_or_dvd he).elim hc hd) ((d:ℚ)*x) ((d:ℚ)*y)
  push_cast
  rw [show ((d:ℚ)*x)^2-2*((d:ℚ)*y)^2=d^2*(x^2-2*y^2) by ring,he]
  field_simp

end Threshold
#print axioms Threshold.computedExponents
#print axioms Threshold.exampleObstruction
