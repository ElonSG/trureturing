import FiveNorm

namespace NoLeafCancellation
-- Reused from FiveEval.lean, FiveLayer.no_value.
theorem no_value (n e q : ℕ) (h : Odd (e+3*n+q)) (c : ℤ) (hc : ¬ 5 ∣ c)
    (x y : ℚ) (he : x^2-2*y^2=5^e*c/2000^n*(9/10)^q) : False := by
  let D := (2000:ℚ)^n*10^q
  have hn : ¬ 5 ∣ c*(16:ℤ)^n*2^q*9^q := by
    intro hd
    have hd₁ := FiveNorm.prime5.dvd_or_dvd hd
    have hd₂ := FiveNorm.prime5.dvd_or_dvd (hd₁.resolve_right
      (fun hl => (by decide : ¬ (5:ℤ) ∣ 9) (FiveNorm.prime5.dvd_of_dvd_pow hl)))
    have hd₃ := FiveNorm.prime5.dvd_or_dvd (hd₂.resolve_right
      (fun hl => (by decide : ¬ (5:ℤ) ∣ 2) (FiveNorm.prime5.dvd_of_dvd_pow hl)))
    exact hc (hd₃.resolve_right (fun hl => (by decide : ¬ (5:ℤ) ∣ 16)
      (FiveNorm.prime5.dvd_of_dvd_pow hl)))
  apply FiveNorm.no_norm _ h _ hn (D*x) (D*y)
  push_cast
  rw [show (D*x)^2-2*(D*y)^2=D^2*(x^2-2*y^2) by ring,he]
  unfold D
  rw [div_pow,show (2000:ℚ)=5^3*16 by norm_num,show (10:ℚ)=5*2 by norm_num,
    mul_pow (5^3) 16,mul_pow 5 2,pow_add,pow_add,pow_mul]
  field_simp


/-- The exponent left by a skeleton matching with internal edges, cross edges,
and edges between two vertices that carry arms. -/
theorem layer (r nu i c a : ℕ) (hr : 2*i+c ≤ r) (hi : i ≤ nu)
    (he : 2*nu ≤ r) :
    4*(i+c+a)+3*(r-(2*i+c)) = (3*r-2*nu)+(2*(nu-i)+c+4*a) := by
  omega

/-- At the first higher layer there is exactly one edge from an internal vertex
to a vertex carrying arms. -/
theorem firstCorrection (nu i c a : ℕ) (hi : i ≤ nu) :
    2*(nu-i)+c+4*a = 1 ↔ i = nu ∧ c = 1 ∧ a = 0 := by
  omega

/-- A cross edge replaces an unmatched internal diagonal by the edge unit
and removes the diagonal at its arm-bearing endpoint. -/
theorem endpointWeights :
    ((-576 : ZMod 5) = 2*16*(2000-208)) ∧
    ((-576 : ZMod 5) = 16*(2000-208*2)) := by decide

theorem nextLayer (B C N U V : ℤ)
    (hN : 5 ∣ N) (hC : ¬ 5 ∣ C)
    (h : (B : ZMod 25) = C * (N + 5*(2*U+V)))
    (hw : ¬ 5 ∣ N/5 + 2*U+V) :
    ∃ D : ℤ, B = 5*D ∧ ¬ 5 ∣ D := by
  obtain ⟨j, hj⟩ := hN
  have hq : N/5 = j := by omega
  rw [hq] at hw
  have hm : (25 : ℤ) ∣ B - C*(N + 5*(2*U+V)) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 25).mp
    push_cast
    rw [h, sub_self]
  obtain ⟨u, hu⟩ := hm
  refine ⟨C*(j + 2*U + V) + 5*u, ?_, ?_⟩
  · rw [hj] at hu
    linear_combination hu
  · intro hd
    have hc : 5 ∣ C*(j + 2*U + V) := by
      obtain ⟨d, hd⟩ := hd
      exact ⟨d-u, by linarith⟩
    exact hw ((FiveNorm.prime5.dvd_or_dvd hc).resolve_left hC)

theorem obstruction (n r nu q : ℕ) (hr : r ≤ n) (hnu : 2*nu ≤ r)
    (hq : Odd q) (hk : Odd (n-r)) (B C N U V : ℤ)
    (hN : 5 ∣ N) (hC : ¬ 5 ∣ C)
    (hB : (B : ZMod 25) = C * (N + 5*(2*U+V)))
    (hw : ¬ 5 ∣ N/5 + 2*U+V) (x y : ℚ)
    (he : x^2-2*y^2 = (5:ℚ)^(3*r-2*nu)*B/2000^n*(9/10)^q) :
    False := by
  obtain ⟨D, hD, hunit⟩ := nextLayer B C N U V hN hC hB hw
  apply no_value n (3*r-2*nu+1) q _ D hunit x y
  · rw [he,hD,Int.cast_mul,Int.cast_ofNat,pow_succ]
    ring
  · obtain ⟨j, hj⟩ := hq
    obtain ⟨a, ha⟩ := hk
    refine ⟨3*r+3*a-nu+j+2, ?_⟩
    omega

theorem oddPath (N : ℤ) (hN : 5 ∣ N)
    (h : 5 ∣ N/5 + (N+2)) :
    N % 25 = 15 := by omega

end NoLeafCancellation
#print axioms NoLeafCancellation.obstruction
#print axioms NoLeafCancellation.oddPath
