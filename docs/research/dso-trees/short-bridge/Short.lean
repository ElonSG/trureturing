import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace ShortBridge

/-- A rank-two weighted path obeys the degree-two norm equations,
which fail at a coefficient of odd valuation. -/
theorem rank_two (a m : ℤ) (h : m=a^2) (r : m%8=2 ∨ m%8=6) : False := by
  have hs : ((a:ZMod 8)^2)=2 ∨ ((a:ZMod 8)^2)=6 := by
    rw [←Int.cast_pow,←h,←ZMod.intCast_mod]
    rcases r with r|r
    · left; rw [show m%↑(8:ℕ)=2 from r]; decide +kernel
    · right; rw [show m%↑(8:ℕ)=6 from r]; decide +kernel
  exact (show ∀ a : ZMod 8, ¬(a^2=2 ∨ a^2=6) by decide +kernel) _ hs

/-- The first and second coefficient constraints in the first small
mixed degree case for a joining path of length three. -/
theorem small_rank_three (a b c m1 m2 : ℤ)
    (h1 : m1=2*a+2*b^2) (h2 : m2=a^2+4*b*c)
    (r1 : m1%8=2) (r2 : m2%16=0) (hc : c%4=2) : False := by
  have h1' : (2*(a:ZMod 16)+2*(b:ZMod 16)^2)=2 ∨
      (2*(a:ZMod 16)+2*(b:ZMod 16)^2)=10 := by
    have h : (m1:ZMod 16)=2 ∨ (m1:ZMod 16)=10 := by
      rw [←ZMod.intCast_mod]
      rcases (show m1 % ↑(16:ℕ)=2 ∨ m1 % ↑(16:ℕ)=10 by norm_num;omega) with h|h
      · left; rw [h]; decide +kernel
      · right; rw [h]; decide +kernel
    rw [h1] at h
    push_cast at h
    exact h
  have h2' : (a:ZMod 16)^2+4*(b:ZMod 16)*(c:ZMod 16)=0 := by
    have h : (m2:ZMod 16)=0 := by
      rw [←ZMod.intCast_mod,show m2%↑(16:ℕ)=0 from r2]; decide +kernel
    rw [h2] at h
    push_cast at h
    exact h
  have hc' : ((c:ZMod 16).val)%4=2 := by
    have hs : (((c:ZMod 16).val : ℕ):ℤ) = c % 16 := ZMod.val_intCast _
    omega
  exact (show ∀ a b c : ZMod 16, c.val%4=2 →
      (2*a+2*b^2=2 ∨ 2*a+2*b^2=10) → a^2+4*b*c≠0 by decide +kernel) _ _ _ hc' h1' h2'

/-- A rank-three square term of even valuation cannot have the required
first two residues if the second factor has even constant term. -/
theorem rank_three_parity (a b c : ZMod 8)
    (h1 : 2*a+2*b^2=6) (h2 : a^2+4*b*c=0) (hc : c.val%2=0) : False := by
  exact (show ∀ a b c : ZMod 8, c.val%2=0 →
    2*a+2*b^2=6 → a^2+4*b*c≠0 by decide +kernel) a b c hc h1 h2


theorem four_even_centers (a b c : ZMod 16)
    (h1 : 2*a+2*b^2=2 ∨ 2*a+2*b^2=10)
    (h2 : a^2+4*b*c=4 ∨ a^2+4*b*c=12)
    (hc : c.val%4=0) : False := by
  exact (show ∀ a b c : ZMod 16, c.val%4=0 →
    (2*a+2*b^2=2 ∨ 2*a+2*b^2=10) → ¬(a^2+4*b*c=4 ∨ a^2+4*b*c=12)
      by decide +kernel) a b c hc h1 h2

theorem four_odd_centers (a b c : ZMod 16)
    (h2 : a^2+4*b*c=8) (hc : c.val%2=0) : 2*c^2=8 := by
  exact (show ∀ a b c : ZMod 16, a^2+4*b*c=8 → c.val%2=0 → 2*c^2=8 by decide +kernel) a b c h2 hc


/-- The numerator of an even endpoint's leaf weight has four distinct
unit square classes modulo eight. -/
theorem even_endpoint (d e z : ZMod 8) (hd : d.val%2=0) (he : e.val%2=0)
    (h : (d-1)*(d^2+1)*(e-1)*(e^2+1)=z^2) : d=e := by
  exact (show ∀ d e z : ZMod 8, d.val%2=0 → e.val%2=0 →
    (d-1)*(d^2+1)*(e-1)*(e^2+1)=z^2 → d=e by decide +kernel) d e z hd he h

/-- A pole of valuation one relative to the principal term in the
odd-odd branch adds two modulo eight. -/
theorem odd_odd_unit (u w z : ZMod 8) (hu : u=3 ∨ u=7) (hw : w=1 ∨ w=5)
    (h : u+2*w=z^2) : u=7 := by
  exact (show ∀ u w z : ZMod 8, u=3 ∨ u=7 → w=1 ∨ w=5 →
    u+2*w=z^2 → u=7 by decide +kernel) u w z hu hw h

/-- An explicit adjacent pair which passes the product-square test
but whose energy numerator is nonsquare modulo five. -/
theorem witness_307_378 :
    (28840500:ℤ)*53867645=39415350^2 ∧
      (8662705345477405092:ℤ)%5=2 ∧ (∀ x : ZMod 5, x^2≠2) := by
  exact ⟨by norm_num,by norm_num,by decide +kernel⟩


/-- The reduced leaf sum of a degree-two-modulo-eight endpoint. -/
theorem leaf_sum_even (d R : ZMod 16) (hd : d.val%8=2)
    (h : R*(d+1)^2=18*(d-1)*(d^2+1)) : R=10 := by
  exact (show ∀ d R : ZMod 16, d.val%8=2 →
    R*(d+1)^2=18*(d-1)*(d^2+1) → R=10 by decide +kernel) d R hd h

/-- The joining edge of an odd endpoint. -/
theorem center_odd (d C : ZMod 16) (hd : d.val%2=1)
    (h : C*(d+2)^2=18*(d^2+4)) : C=10 := by
  exact (show ∀ d C : ZMod 16, d.val%2=1 →
    C*(d+2)^2=18*(d^2+4) → C=10 by decide +kernel) d C hd h

/-- When d=2+8k, cancel the factor sixteen in (d+2)^2 before reducing. -/
theorem center_even (k C : ZMod 8)
    (h : C*(1+2*k)^2=9*(1+4*k+8*k^2)) :
    C=if k.val%2=0 then 1 else 5 := by
  exact (show ∀ k C : ZMod 8, C*(1+2*k)^2=9*(1+4*k+8*k^2) →
    C=if k.val%2=0 then 1 else 5 by decide +kernel) k C h

/-- The first two coefficient residues of the regular mixed length-three case. -/
theorem three_residues (C R : ZMod 16)
    (hC : C.val%8=1 ∨ C.val%8=5) (hR : R.val%4=0) :
    (10+C+9+10+R).val%8=(C.val+5+R.val)%8 ∧
    10*(9+10+R)+C*(10+R)+9*R=(if C.val%8=1 then 8 else 0) := by
  exact (show ∀ C R : ZMod 16, (C.val%8=1 ∨ C.val%8=5) → R.val%4=0 →
    (10+C+9+10+R).val%8=(C.val+5+R.val)%8 ∧
    10*(9+10+R)+C*(10+R)+9*R=(if C.val%8=1 then 8 else 0)
    by decide +kernel) C R hC hR

/-- The explicit adjacent pair checks the cleared numerator and its
binary and prime-five residues in the same arithmetic. -/
theorem witness_numerator :
    let d : ℤ := 307
    let e : ℤ := 378
    let a := (d-1)*(d^2+1)
    let b := (e-1)*(e^2+1)
    let z : ℤ := 39415350
    let n := (d+e)^2*(a*(e+1)^2+b*(d+1)^2+2*z*(d+1)*(e+1))+
      (d^2+e^2)*(d+1)^2*(e+1)^2
    z^2=a*b ∧ n%32=4 ∧ n%5=2 := by
  norm_num


/-- The length-two second coefficient when a regular endpoint has degree
zero modulo four and the other is zero or one modulo four. -/
theorem two_even_center (R C S D : ZMod 16)
    (hR : R.val%8=6) (hC : C.val%8=2)
    (hS : S.val%8=6 ∨ S.val%4=0) (hD : D.val%8=2) :
    R*S+R*D+C*S=12 := by
  exact (show ∀ R C S D : ZMod 16, R.val%8=6 → C.val%8=2 →
    (S.val%8=6 ∨ S.val%4=0) → D.val%8=2 → R*S+R*D+C*S=12
    by decide +kernel) R C S D hR hC hS hD

/-- An integral-at-two rank-two norm fails when M₁ is four modulo eight
and M₂ is zero modulo sixteen. -/
theorem two_odd_centers (a b : ZMod 16)
    (h1 : (2*a+2*b^2).val%8=4) (h2 : a^2=0) : False := by
  exact (show ∀ a b : ZMod 16, (2*a+2*b^2).val%8=4 → a^2≠0
    by decide +kernel) a b h1 h2

#print axioms rank_two
#print axioms small_rank_three
#print axioms rank_three_parity
#print axioms four_even_centers
#print axioms four_odd_centers
#print axioms even_endpoint
#print axioms odd_odd_unit
#print axioms witness_307_378
#print axioms leaf_sum_even
#print axioms center_odd
#print axioms center_even
#print axioms three_residues
#print axioms witness_numerator
#print axioms two_even_center
#print axioms two_odd_centers
end ShortBridge
