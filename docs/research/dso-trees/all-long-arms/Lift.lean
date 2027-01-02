import CenterDegree

namespace Lift
open Polynomial

private theorem three (a b : ℤ) (h : (a^2-2*b^2)%3=0) : 3∣a ∧ 3∣b := by
  have ha : a%3=0 ∨ a%3=1 ∨ a%3=2 := by omega
  have hb : b%3=0 ∨ b%3=1 ∨ b%3=2 := by omega
  simp only [sq, Int.sub_emod,Int.mul_emod,Int.emod_emod] at h
  rcases ha with ha|ha|ha <;> rcases hb with hb|hb|hb <;> norm_num [ha,hb] at h
  omega

private theorem descend {C D J R : ℤ} (hc : C%3=1) (hd : D%3=1)
    (hj : J%3≠0) (hr : R%9=3 ∨ R%9=6)
    (k : ℕ) (x y z : ℤ) (hz : z ≠ 0)
    (h : J*(C*x^2-2*D*y^2)=9^k*R*z^2) : False := by
  have step : ∀ (a b c : ℤ) (l : ℕ), J*(C*a^2-2*D*b^2)=9^l*R*c^2 → 3∣a ∧ 3∣b := by
    intro a b c l he
    apply three
    have he' : (J*(C*a^2-2*D*b^2))%3=0 := by
      rw [he]
      have h0 : R%3=0 := by omega
      rw [Int.mul_emod, Int.mul_emod (9^l) R, h0]
      simp
    have ha' : a%3=0 ∨ a%3=1 ∨ a%3=2 := by omega
    have hb' : b%3=0 ∨ b%3=1 ∨ b%3=2 := by omega
    simp only [sq,Int.mul_emod,Int.sub_emod,Int.emod_emod,hc,hd] at he' ⊢
    have hj' : J%3=1 ∨ J%3=2 := by omega
    rcases hj' with hj' | hj' <;> rcases ha' with ha'|ha'|ha' <;>
      rcases hb' with hb'|hb'|hb' <;> norm_num [hj',ha',hb'] at he'
    all_goals norm_num [ha',hb']
  induction k generalizing x y with
  | zero =>
    rw [pow_zero,one_mul] at h
    have aux : ∀ n : ℕ, ∀ a b c : ℤ, c.natAbs=n → c≠0 → J*(C*a^2-2*D*b^2)=R*c^2 → False := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro a b c hn hne he
        obtain ⟨⟨a',ha⟩,⟨b',hb⟩⟩ := step a b c 0 (by simpa using he)
        rw [ha,hb] at he
        have h9 : (R*c^2)%9=0 := by
          rw [← he]
          exact Int.emod_eq_zero_of_dvd ⟨J*(C*a'^2-2*D*b'^2),by ring⟩
        rw [Int.mul_emod] at h9
        have hc' : 3∣c := by
          have h9' : c^2%3=0 := by rcases hr with hr|hr <;> rw [hr] at h9 <;> omega
          exact (Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime (3:ℤ).natAbs)).dvd_of_dvd_pow
            (by omega : 3∣c^2)
        obtain ⟨c',hc'⟩ := hc'
        rw [hc'] at he
        have hlt : c'.natAbs < n := by omega
        apply ih c'.natAbs hlt a' b' c' rfl (by omega)
        apply mul_left_cancel₀ (show (9:ℤ)≠0 by decide)
        linear_combination he
    exact aux _ x y z rfl hz h
  | succ k ih =>
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := step x y z _ h
    rw [ha,hb,pow_succ] at h
    apply ih a b
    apply mul_left_cancel₀ (show (9:ℤ)≠0 by decide)
    linear_combination h

theorem evaluation {P : ℤ[X]} (A B J R : ℤ) (ha : A%3=1) (hb : B%3=1)
    (hj : J%3≠0) (hr : R%9=3 ∨ R%9=6)
    (k : ℕ) (h : (J:ℚ)*P.eval₂ (Int.castRingHom ℚ) ((A:ℚ)/B)=9^k*R) :
    ¬ CenterDegree.norm P := by
  rintro ⟨G,H,hP⟩
  let u := (A:ℚ)/B
  let x := G.eval₂ (Int.castRingHom ℚ) u
  let y := H.eval₂ (Int.castRingHom ℚ) u
  have he : (J:ℚ)*(u^(P.natDegree%2)*x^2-2*u^((P.natDegree+1)%2)*y^2)=9^k*R := by
    have hm := congrArg (eval₂ (Int.castRingHom ℚ) u) hP
    simp only [eval₂_sub,eval₂_mul,eval₂_pow,eval₂_X,eval₂_ofNat] at hm
    change (J:ℚ)*P.eval₂ (Int.castRingHom ℚ) u = _ at h
    rw [hm] at h
    exact h
  have hx : x = (x.num:ℚ)/x.den := by rw [Rat.num_div_den]
  have hy : y = (y.num:ℚ)/y.den := by rw [Rat.num_div_den]
  have hz : (x.den:ℤ)*(y.den:ℤ) ≠ 0 := by positivity
  have hb' : (B:ℚ)≠0 := by exact_mod_cast (show B≠0 by omega)
  let C := A^(P.natDegree%2)*B^((P.natDegree+1)%2)
  let D := A^((P.natDegree+1)%2)*B^(P.natDegree%2)
  have hp : P.natDegree%2=0 ∨ P.natDegree%2=1 := by omega
  have hc : C%3=1 := by
    unfold C
    rcases hp with hp|hp <;>
      first
      | rw [hp,show (P.natDegree+1)%2=1 by omega]; simpa using hb
      | rw [hp,show (P.natDegree+1)%2=0 by omega]; simpa using ha
  have hd : D%3=1 := by
    unfold D
    rcases hp with hp|hp <;>
      first
      | rw [hp,show (P.natDegree+1)%2=1 by omega]; simpa using ha
      | rw [hp,show (P.natDegree+1)%2=0 by omega]; simpa using hb
  apply descend hc hd hj (R:=B*R)
    (by rw [Int.mul_emod]; have hs : B%9=1 ∨ B%9=4 ∨ B%9=7 := by omega
        rcases hs with hs|hs|hs <;> rcases hr with hr|hr <;> norm_num [hs,hr])
    k (x.num*y.den) (y.num*x.den) _ hz
  rw [hx,hy] at he
  unfold C D
  apply Int.cast_injective (α:=ℚ)
  push_cast
  rcases hp with hp|hp
  · rw [hp,show (P.natDegree+1)%2=1 by omega] at he ⊢
    unfold u at he
    field_simp at he
    linear_combination he
  · rw [hp,show (P.natDegree+1)%2=0 by omega] at he ⊢
    unfold u at he
    field_simp at he
    linear_combination he

def v (n : ℕ) (z : ℤ) : ℤ := 1-9^n*z
def f (n : ℕ) (z : ℤ) (b : ℕ) : ℤ :=
  9^(n-b)*z + 9^(b-n)*(v n z)^b*(v n z-(9*v n z)^2)
def tail (n : ℕ) (z : ℤ) (b : ℕ) : ℤ :=
  9^(1+min n (b-1)-min n b) * f n z (b-1)
def pair (n : ℕ) (z : ℤ) : List ℕ → ℤ × ℤ
  | [] => (1,0)
  | b :: s => (f n z b * (pair n z s).1,
      tail n z b * (pair n z s).1 + f n z b * (pair n z s).2)

private theorem nine_pow (b : ℕ) (hb : 0 < b) : ((9:ℤ)^b : ZMod 9) = 0 := by
  push_cast
  rw [show (9 : ZMod 9) = 0 by decide, zero_pow hb.ne']

private theorem reduced_f (n : ℕ) (hn : n>0) (z : ℤ) (b : ℕ) :
    (f n z b : ZMod 9) =
    if b<n then 1 else if b=n then (z:ZMod 9)+1 else (z : ZMod 9) := by
  have hv : (v n z : ZMod 9) = 1 := by
    unfold v
    push_cast
    rw [show (9:ZMod 9)=0 by decide,zero_pow hn.ne']
    simp
  unfold f
  push_cast
  rw [hv,show (9:ZMod 9)=0 by decide]
  simp
  rcases lt_trichotomy b n with h | h | h
  · rw [ite_eq_left h, zero_pow (show n-b≠0 by omega), show b-n=0 by omega]
    simp
  · subst b
    simp
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), zero_pow (show b-n≠0 by omega),show n-b=0 by omega]
    simp

private theorem reduced_tail (n : ℕ) (hn : n>0) (z : ℤ) (b : ℕ) (hb : b>0) :
    (tail n z b : ZMod 9) = if b≤n then 1 else 0 := by
  unfold tail
  push_cast
  rw [reduced_f n hn,show (9:ZMod 9)=0 by decide]
  by_cases h : b≤n
  · rw [ite_eq_left h,ite_eq_left (show b-1<n by omega),show 1+min n (b-1)-min n b=0 by omega]
    simp
  · rw [ite_eq_right h,zero_pow (show 1+min n (b-1)-min n b≠0 by omega)]
    simp

private theorem later (n : ℕ) (hn : n>0) (z : ℤ) (s : List ℕ)
    (h : ∀ b ∈ s, n < b) :
    ((pair n z s).1 : ZMod 9)= (z : ZMod 9)^s.length ∧
    ((pair n z s).2 : ZMod 9)=0 := by
  induction s with
  | nil => simp [pair]
  | cons b s ih =>
    have hb := h b (by simp)
    obtain ⟨hw,ht⟩ := ih (fun a ha => h a (by simp [ha]))
    simp only [pair,List.length_cons,Int.cast_mul,Int.cast_add,hw,ht,
      reduced_f n hn,reduced_tail n hn z b (by omega)]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),pow_succ]
    simp [mul_comm]

def layer (P : ℤ[X]) (n : ℕ) (s : List ℕ) (a c : ℤ) : Prop :=
  ∀ z : ℤ, z=1 ∨ z=4 → ∃ A B J R : ℤ, ∃ k : ℕ,
    A%3=1 ∧ B%3=1 ∧ J%3≠0 ∧
    (J:ℚ)*P.eval₂ (Int.castRingHom ℚ) ((A:ℚ)/B)=9^k*R ∧
    (R : ZMod 9) = (a : ZMod 9) *
      ((c : ZMod 9)*(pair n z s).1 - (pair n z s).2)

private theorem residue (x : ℤ) (h : (x : ZMod 9)=3 ∨ (x : ZMod 9)=6) :
    x%9=3 ∨ x%9=6 := by
  rcases h with h | h
  · have h9 : ((x-3:ℤ) : ZMod 9)=0 := by push_cast; rw [h,sub_self]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h9
    omega
  · have h9 : ((x-6:ℤ) : ZMod 9)=0 := by push_cast; rw [h,sub_self]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h9
    omega

private theorem unit_factor (a : ℤ) (ha : a%3≠0) (x : ZMod 9) (hx : x=3 ∨ x=6) :
    (a : ZMod 9)*x=3 ∨ (a : ZMod 9)*x=6 := by
  have h : ∀ b : ZMod 9, b≠0 → b≠3 → b≠6 → ∀ x : ZMod 9, x=3 ∨ x=6 → b*x=3 ∨ b*x=6 := by
    decide +kernel
  apply h _ _ _ _ _ hx
  · intro h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    omega
  · intro h3
    have h0 : ((a-3:ℤ) : ZMod 9)=0 := by push_cast; rw [h3,sub_self]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    omega
  · intro h6
    have h0 : ((a-6:ℤ) : ZMod 9)=0 := by push_cast; rw [h6,sub_self]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    omega

private theorem use_layer {P : ℤ[X]} {n : ℕ} {s : List ℕ} {a c : ℤ}
    (ha : a%3≠0) (h : layer P n s a c)
    (z : ℤ) (hz : z=1 ∨ z=4)
    (he : (c : ZMod 9)*(pair n z s).1 - (pair n z s).2 = 3 ∨
      (c : ZMod 9)*(pair n z s).1 - (pair n z s).2 = 6) : ¬ CenterDegree.norm P := by
  obtain ⟨A,B,J,R,k,hA,hB,hJ,hP,hR⟩ := h z hz
  have hr := residue R (by rw [hR]; exact unit_factor a ha _ he)
  exact evaluation A B J R hA hB hJ hr k hP

theorem second {P : ℤ[X]} {n b : ℕ} {s : List ℕ} {a : ℤ}
    (hb : 0<b) (hn : b<n) (hs : ∀ i ∈ s, n < i)
    (ha : a%3≠0) (h : layer P n (b::n::s) a 0) : ¬ CenterDegree.norm P := by
  apply use_layer ha h 1 (.inl rfl)
  obtain ⟨hw,ht⟩ := later n (by omega) 1 s hs
  simp only [pair,Int.cast_add,Int.cast_mul,hw,ht,
    reduced_f n (by omega),reduced_tail n (by omega) 1 b hb,reduced_tail n (by omega) 1 n (by omega)]
  rw [ite_eq_left hn,ite_eq_left hn.le,ite_eq_right (lt_irrefl n),ite_eq_left le_rfl]
  norm_num
  decide

private theorem one_or_four (c : ℤ) (hc : c%3=2) :
    ∃ z : ℤ, (z=1 ∨ z=4) ∧
      ((c : ZMod 9)*((z : ZMod 9)+1)-1=3 ∨ (c : ZMod 9)*((z : ZMod 9)+1)-1=6) := by
  have hr : c%9=2 ∨ c%9=5 ∨ c%9=8 := by omega
  rcases hr with h | h | h
  · have he : (c : ZMod 9) = 2 := by
      apply sub_eq_zero.mp
      rw [← Int.cast_ofNat, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
      omega
    exact ⟨1,.inl rfl,by rw [he]; decide⟩
  · have he : (c : ZMod 9) = 5 := by
      apply sub_eq_zero.mp
      rw [← Int.cast_ofNat, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
      omega
    exact ⟨4,.inr rfl,by rw [he]; decide⟩
  · have he : (c : ZMod 9) = 8 := by
      apply sub_eq_zero.mp
      rw [← Int.cast_ofNat, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
      omega
    exact ⟨1,.inl rfl,by rw [he]; decide⟩

private theorem prod_unit (x : ZMod 9) (z : ℤ) (hz : z=1 ∨ z=4)
    (hx : x=3 ∨ x=6) (k : ℕ) :
    x*(z : ZMod 9)^k=3 ∨ x*(z : ZMod 9)^k=6 := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ,← mul_assoc]
    rcases hz with rfl | rfl <;> rcases ih with ih | ih <;> rw [ih] <;> decide

theorem first {P : ℤ[X]} {n : ℕ} {s : List ℕ} {a c : ℤ}
    (hn : 0<n) (hs : ∀ i ∈ s, n < i)
    (ha : a%3≠0) (hc : c%3=2) (h : layer P n (n::s) a c) : ¬ CenterDegree.norm P := by
  obtain ⟨z,hz,he⟩ := one_or_four c hc
  apply use_layer ha h z hz
  obtain ⟨hw,ht⟩ := later n hn z s hs
  simp only [pair,Int.cast_add,Int.cast_mul,hw,ht,reduced_f n hn,reduced_tail n hn z n hn]
  simp
  have eqn : (c : ZMod 9)*((z : ZMod 9)+1)*(z : ZMod 9)^s.length -
      (z : ZMod 9)^s.length = ((c : ZMod 9)*((z : ZMod 9)+1)-1)*(z : ZMod 9)^s.length := by ring
  rw [←mul_assoc,eqn]
  exact prod_unit _ _ hz he _

theorem third {P : ℤ[X]} {n b u : ℕ} {s : List ℕ} {a c : ℤ}
    (hb : 0<b) (hu : b<u) (hn : u<n) (hs : ∀ i ∈ s, n < i)
    (ha : a%3≠0) (hc : c%3=1) (h : layer P n (b::u::n::s) a c) : ¬ CenterDegree.norm P := by
  obtain ⟨z,hz,he⟩ := one_or_four (c-2) (by omega)
  apply use_layer ha h z hz
  obtain ⟨hw,ht⟩ := later n (by omega) z s hs
  simp only [pair,Int.cast_add,Int.cast_mul,hw,ht,
    reduced_f n (by omega),reduced_tail n (by omega) z b hb,
    reduced_tail n (by omega) z u (by omega),reduced_tail n (by omega) z n (by omega)]
  rw [ite_eq_left (show b<n by omega),ite_eq_left (show b≤n by omega),
    ite_eq_left hn,ite_eq_left hn.le,ite_eq_right (lt_irrefl n),ite_eq_left le_rfl]
  simp
  have eqn : (c : ZMod 9) * (((z : ZMod 9)+1)* (z : ZMod 9)^s.length) -
      (((z : ZMod 9)+1)* (z : ZMod 9)^s.length +
        (((z : ZMod 9)+1)* (z : ZMod 9)^s.length + (z : ZMod 9)^s.length)) =
      (((c-2:ℤ):ZMod 9)*((z:ZMod 9)+1)-1) * (z : ZMod 9)^s.length := by
    push_cast
    ring
  rw [eqn]
  exact prod_unit _ _ hz he _

def reduction (P : ℤ[X]) : Prop :=
  (P.map (Int.castRingHom (ZMod 3)) = X^(P.natDegree-1)*(X-1)) ∨
  (∃ (n : ℕ) (s : List ℕ) (a c : ℤ), 0<n ∧ (∀ i ∈ s, n < i) ∧
    a%3≠0 ∧ c%3=2 ∧ layer P n (n::s) a c) ∨
  (∃ (n b : ℕ) (s : List ℕ) (a : ℤ), 0<b ∧ b<n ∧ (∀ i ∈ s, n < i) ∧
    a%3≠0 ∧ layer P n (b::n::s) a 0) ∨
  (∃ (n b u : ℕ) (s : List ℕ) (a c : ℤ), 0<b ∧ b<u ∧ u<n ∧ (∀ i ∈ s, n < i) ∧
    a%3≠0 ∧ c%3=1 ∧ layer P n (b::u::n::s) a c)

theorem obstruction {P : ℤ[X]} (h : reduction P) : ¬ CenterDegree.norm P := by
  rcases h with h | ⟨n,s,a,c,hn,hs,ha,hc,h⟩ | ⟨n,b,s,a,hb,hn,hs,ha,h⟩ |
      ⟨n,b,u,s,a,c,hb,hu,hn,hs,ha,hc,h⟩
  · exact CenterDegree.star_or_leaves (P.natDegree-1) 0 (by simpa using h)
  · exact first hn hs ha hc h
  · exact second hb hn hs ha h
  · exact third hb hu hn hs ha hc h

open Matrix
open D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation

theorem irrational {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ht : G.IsAcyclic) (h : (diminishedSomborMatrix G).IsHermitian)
    (D : ℕ) (hD : 0 < D) (i j : Fin n) (he : G.Adj i j) (q : ℕ)
    (hw : D ^ 2 * (G.degree i ^ 2 + G.degree j ^ 2) =
      2 * (G.degree i + G.degree j) ^ 2 * q)
    (P : ℤ[X]) (d : ℕ) (hp : P.Monic) (h0 : P.coeff 0 ≠ 0)
    (hc : (∏ i, (X - C ((D:ℝ) / Real.sqrt 2 * h.eigenvalues i))) =
      (X:ℝ[X])^d * (P.map (algebraMap ℤ ℝ)).comp (X^2))
    (hr : reduction P) : Irrational (diminishedSomborEnergy G) := by
  by_contra hn
  exact obstruction hr (ForestTransfer.norm_form_div_sqrt G ht h hn D hD i j he q hw P d hp h0 hc)

#print axioms evaluation
#print axioms first
#print axioms second
#print axioms third
#print axioms irrational
end Lift
