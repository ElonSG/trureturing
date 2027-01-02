import Lift

namespace MixedLift
open Polynomial

def layer (P : ℤ[X]) (n : ℕ) (s : List ℕ) (a b : ℤ) (e : ℕ) : Prop :=
  ∀ z : ℤ, z=1 ∨ z=2 ∨ z=4 ∨ z=5 → ∃ A B J R : ℤ, ∃ k : ℕ,
    A%3=1 ∧ B%3=1 ∧ J%3≠0 ∧
    (J:ℚ)*P.eval₂ (Int.castRingHom ℚ) ((A:ℚ)/B)=9^k*R ∧
    (R : ZMod 9) = 3^e * ((a : ZMod 9)*(Lift.pair n z s).1 -
      (b : ZMod 9)*(Lift.pair n z s).2)

private theorem to_layer {P : ℤ[X]} {n : ℕ} {s : List ℕ} {a b c : ℤ}
    (h : layer P n s a b 0) (hc : (b : ZMod 9)*c = a) :
    Lift.layer P n s b c := by
  intro z hz
  obtain ⟨A,B,J,R,k,hA,hB,hJ,hP,hR⟩ := h z (by omega)
  refine ⟨A,B,J,R,k,hA,hB,hJ,hP,?_⟩
  rw [hR,pow_zero,one_mul,←hc]
  ring

private theorem reduced_first (n : ℕ) (hn : n>0) (z : ℤ) (s : List ℕ)
    (h : ∀ i ∈ s, n < i) :
    ((Lift.pair n z (n::s)).1 : ZMod 9)= ((z : ZMod 9)+1)*(z:ZMod 9)^s.length ∧
    ((Lift.pair n z (n::s)).2 : ZMod 9)= (z : ZMod 9)^s.length := by
  have hv : (Lift.v n z : ZMod 9)=1 := by
    unfold Lift.v
    push_cast
    rw [show (9:ZMod 9)=0 by decide,zero_pow hn.ne']
    simp
  have hf : (Lift.f n z n : ZMod 9) = (z : ZMod 9)+1 := by
    unfold Lift.f
    push_cast
    rw [hv,show (9:ZMod 9)=0 by decide]
    simp
  have ht : (Lift.tail n z n : ZMod 9) = 1 := by
    unfold Lift.tail Lift.f
    push_cast
    rw [hv,show (9:ZMod 9)=0 by decide,
      show 1+min n (n-1)-min n n=0 by omega,
      show n-(n-1)=1 by omega,show n-1-n=0 by omega]
    simp
  have hs : ((Lift.pair n z s).1 : ZMod 9)= (z : ZMod 9)^s.length ∧
      ((Lift.pair n z s).2 : ZMod 9)=0 := by
    induction s with
    | nil => simp [Lift.pair]
    | cons b s ih =>
      have hb := h b (by simp)
      obtain ⟨hw,hw'⟩ := ih (fun i hi => h i (by simp [hi]))
      have hf' : (Lift.f n z b : ZMod 9)=(z : ZMod 9) := by
        unfold Lift.f
        push_cast
        rw [hv,show (9:ZMod 9)=0 by decide,zero_pow (show b-n≠0 by omega),show n-b=0 by omega]
        simp
      have ht' : (Lift.tail n z b : ZMod 9)=0 := by
        unfold Lift.tail
        push_cast
        rw [show (9:ZMod 9)=0 by decide,zero_pow (show 1+min n (b-1)-min n b≠0 by omega)]
        simp
      simp [Lift.pair,hf',ht',hw,hw',pow_succ,mul_comm]
  simp [Lift.pair,hf,ht,hs.1,hs.2]

private theorem nonunit (b : ℤ) (hb : b%3=0) :
    (b : ZMod 9)=0 ∨ (b : ZMod 9)=3 ∨ (b : ZMod 9)=6 := by
  have hh : b%9=0 ∨ b%9=3 ∨ b%9=6 := by omega
  rcases hh with hh | hh | hh
  · exact .inl ((ZMod.intCast_zmod_eq_zero_iff_dvd b 9).mpr (by omega))
  · right
    left
    have he : ((b-3:ℤ) : ZMod 9)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr (by omega)
    push_cast at he
    exact sub_eq_zero.mp he
  · right
    right
    have he : ((b-6:ℤ) : ZMod 9)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr (by omega)
    push_cast at he
    exact sub_eq_zero.mp he

private theorem unit (a : ℤ) (ha : a%3≠0) :
    (a : ZMod 9)≠0 ∧ (a : ZMod 9)≠3 ∧ (a : ZMod 9)≠6 := by
  refine ⟨?_,?_,?_⟩
  · intro hz
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
    omega
  · intro hz
    have he : ((a-3:ℤ) : ZMod 9)=0 := by push_cast; rw [hz,sub_self]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at he
    omega
  · intro hz
    have he : ((a-6:ℤ) : ZMod 9)=0 := by push_cast; rw [hz,sub_self]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at he
    omega

private theorem residue (x : ℤ) (h : (x : ZMod 9)=3 ∨ (x : ZMod 9)=6) :
    x%9=3 ∨ x%9=6 := by
  rcases h with h | h
  · have h9 : ((x-3:ℤ) : ZMod 9)=0 := by push_cast; rw [h,sub_self]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h9
    omega
  · have h9 : ((x-6:ℤ) : ZMod 9)=0 := by push_cast; rw [h,sub_self]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h9
    omega

private theorem leading_choice (a b : ℤ) (ha : a%3≠0) (hb : b%3=0)
    (e : ℕ) (he : e≤1) :
    ∃ z : ℤ, (z=1 ∨ z=2 ∨ z=4 ∨ z=5) ∧
      (3^e*((a : ZMod 9)*((z : ZMod 9)+1)-b)=3 ∨
       3^e*((a : ZMod 9)*((z : ZMod 9)+1)-b)=6) := by
  have h : ∀ x y : ZMod 9, x≠0 → x≠3 → x≠6 → y=0 ∨ y=3 ∨ y=6 →
      ∀ t : Fin 2, (3^t.val*(x*2-y)=3 ∨ 3^t.val*(x*2-y)=6) ∨
        (3^t.val*(x*3-y)=3 ∨ 3^t.val*(x*3-y)=6) ∨
        (3^t.val*(x*6-y)=3 ∨ 3^t.val*(x*6-y)=6) := by decide +kernel
  obtain ⟨ha0,ha3,ha6⟩ := unit a ha
  rcases h _ _ ha0 ha3 ha6 (nonunit b hb) ⟨e,by omega⟩ with hr | hr | hr
  · exact ⟨1,by omega,by norm_num; exact hr⟩
  · exact ⟨2,by omega,by norm_num; exact hr⟩
  · exact ⟨5,by omega,by norm_num; exact hr⟩

private theorem carry_unit (x : ZMod 9) (hx : x=3 ∨ x=6) (z : ℤ)
    (hz : z=1 ∨ z=2 ∨ z=4 ∨ z=5) (k : ℕ) :
    x*(z : ZMod 9)^k=3 ∨ x*(z : ZMod 9)^k=6 := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ,← mul_assoc]
    rcases hz with rfl | rfl | rfl | rfl <;> rcases ih with ih | ih <;> rw [ih] <;> decide

theorem leading {P : ℤ[X]} {n : ℕ} {s : List ℕ} {a b : ℤ} {e : ℕ}
    (hn : 0<n) (hs : ∀ i ∈ s, n < i) (ha : a%3≠0) (hb : b%3=0) (he : e≤1)
    (h : layer P n (n::s) a b e) : ¬ CenterDegree.norm P := by
  obtain ⟨z,hz,hr⟩ := leading_choice a b ha hb e he
  obtain ⟨A,B,J,R,k,hA,hB,hJ,hP,hR⟩ := h z hz
  obtain ⟨hw,ht⟩ := reduced_first n hn z s hs
  rw [hw,ht] at hR
  have hres : (R : ZMod 9)=3 ∨ (R : ZMod 9)=6 := by
    rw [hR,show 3^e*((a:ZMod 9)*(((z:ZMod 9)+1)*(z:ZMod 9)^s.length) -
      (b:ZMod 9)*(z:ZMod 9)^s.length) =
      3^e*((a:ZMod 9)*((z:ZMod 9)+1)-b)*(z:ZMod 9)^s.length by ring]
    exact carry_unit _ hr z hz _
  exact Lift.evaluation A B J R hA hB hJ (residue R hres) k hP

private theorem inverse (a b : ℤ) (hb : b%3≠0) :
    ∃ c : ℤ, (b : ZMod 9)*c=a := by
  obtain ⟨h0,h3,h6⟩ := unit b hb
  have h : ∀ x : ZMod 9, x≠0 → x≠3 → x≠6 → x^6=1 := by decide +kernel
  refine ⟨b^5*a,?_⟩
  push_cast
  rw [← mul_assoc, ← pow_succ', h _ h0 h3 h6, one_mul]

def test (P : ℤ[X]) (a b : ℤ) (e : ℕ) : Prop :=
  ∃ (i j k : ℕ) (s : List ℕ),
    0 < i ∧ i < j ∧ j < k ∧ (∀ x ∈ s, k < x) ∧
    layer P i (i::j::k::s) a b e ∧
    layer P j (i::j::k::s) a b e ∧
    layer P k (i::j::k::s) a b e

private theorem second_choice (c : ℤ) (hc : c%3=0) :
    ∃ z : ℤ, (z=1 ∨ z=4) ∧
      (((c:ZMod 9)*((z:ZMod 9)+1)-((z:ZMod 9)+2))=3 ∨
       ((c:ZMod 9)*((z:ZMod 9)+1)-((z:ZMod 9)+2))=6) := by
  rcases nonunit c hc with h | h | h
  · exact ⟨1,by omega,by rw [h]; decide⟩
  · exact ⟨1,by omega,by rw [h]; decide⟩
  · exact ⟨4,by omega,by rw [h]; decide⟩

private theorem second {P : ℤ[X]} {i j : ℕ} {s : List ℕ} {b c : ℤ}
    (hi : 0 < i) (hj : i < j) (hs : ∀ u ∈ s, j < u)
    (hb : b%3≠0) (hc : c%3=0) (h : Lift.layer P j (i::j::s) b c) :
    ¬ CenterDegree.norm P := by
  obtain ⟨z,hz,hr⟩ := second_choice c hc
  obtain ⟨A,B,J,R,l,hA,hB,hJ,hP,hR⟩ := h z hz
  obtain ⟨hw,ht⟩ := reduced_first j (by omega) z s hs
  have hv : (Lift.v j z : ZMod 9)=1 := by
    unfold Lift.v
    push_cast
    rw [show (9:ZMod 9)=0 by decide,zero_pow (show j≠0 by omega)]
    simp
  have hf : (Lift.f j z i : ZMod 9)=1 := by
    unfold Lift.f
    push_cast
    rw [hv,show (9:ZMod 9)=0 by decide,zero_pow (show j-i≠0 by omega),show i-j=0 by omega]
    simp
  have hg : (Lift.tail j z i : ZMod 9)=1 := by
    unfold Lift.tail Lift.f
    push_cast
    rw [hv,show (9:ZMod 9)=0 by decide,show 1+min j (i-1)-min j i=0 by omega,
      zero_pow (show j-(i-1)≠0 by omega),show i-1-j=0 by omega]
    simp
  have hh : (R : ZMod 9)=3 ∨ (R : ZMod 9)=6 := by
    rw [hR]
    simp only [Lift.pair,Int.cast_mul,Int.cast_add,hf,hg]
    have hw' : ((Lift.pair j z (j::s)).1 : ZMod 9) = ((z : ZMod 9)+1)*(z:ZMod 9)^s.length := hw
    have ht' : ((Lift.pair j z (j::s)).2 : ZMod 9) = (z:ZMod 9)^s.length := ht
    simp only [Lift.pair,Int.cast_mul,Int.cast_add] at hw' ht'
    rw [hw',ht']
    have eqn : (b : ZMod 9) * ((c : ZMod 9) * (1 * (((z : ZMod 9)+1)*(z:ZMod 9)^s.length)) -
        (1*(((z : ZMod 9)+1)*(z:ZMod 9)^s.length)+1*(z:ZMod 9)^s.length)) =
        (b : ZMod 9)*(((c:ZMod 9)*((z:ZMod 9)+1)-((z:ZMod 9)+2))*(z:ZMod 9)^s.length) := by ring
    rw [eqn]
    have hunit : ∀ x y : ZMod 9, x≠0 → x≠3 → x≠6 → y=3 ∨ y=6 → x*y=3 ∨ x*y=6 := by decide +kernel
    obtain ⟨h0,h3,h6⟩ := unit b hb
    exact hunit _ _ h0 h3 h6 (carry_unit _ hr z (by omega) _)
  exact Lift.evaluation A B J R hA hB hJ (residue R hh) l hP

theorem obstruction {P : ℤ[X]} {a b : ℤ} {e : ℕ} (ht : test P a b e)
    (he : e≤1) (hu : b%3≠0 → e=0) (ha : b%3=0 → a%3≠0) :
    ¬ CenterDegree.norm P := by
  obtain ⟨i,j,k,s,hi,hj,hk,hs,h₁,h₂,h₃⟩ := ht
  by_cases hb : b%3=0
  · exact leading hi (by simp; exact ⟨hj,hj.trans hk,fun x hx => (hj.trans hk).trans (hs x hx)⟩)
      (ha hb) hb he h₁
  have he0 := hu hb
  subst e
  obtain ⟨c,hc⟩ := inverse a b hb
  rcases (show c%3=0 ∨ c%3=1 ∨ c%3=2 by omega) with h0|h1|h2
  · exact second hi hj (by simp; exact ⟨hk,fun u hu => hk.trans (hs u hu)⟩) hb h0 (to_layer h₂ hc)
  · exact Lift.third hi hj hk hs hb h1 (to_layer h₃ hc)
  · exact Lift.first hi (by simp; exact ⟨hj,hj.trans hk,fun x hx => (hj.trans hk).trans (hs x hx)⟩)
      hb h2 (to_layer h₁ hc)

def baseA (d r : ℕ) : ℤ := (((d:ℤ)+1)^2-18*r*((d:ℤ)^2+1))*((d:ℤ)+2)^2
def baseB (d : ℕ) : ℤ := 2*((d:ℤ)^2+4)*((d:ℤ)+1)^2

private theorem factor (x : ℕ) (hx : x>0) :
    ∃ k : ℕ, ∃ y : ℤ, (x : ℤ)=3^k*y ∧ y%3≠0 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h : 3∣x
    · obtain ⟨q,hq⟩ := h
      obtain ⟨k,y,hk,hy⟩ := ih q (by omega) (by omega)
      exact ⟨k+1,y,by rw [hq,Nat.cast_mul,hk,pow_succ]; push_cast; ring,hy⟩
    · exact ⟨0,x,by simp,by omega⟩

private theorem residue_pow (x : ℤ) (hx : x%3≠0) : x^2%3=1 := by
  rw [sq,Int.mul_emod]
  rcases (show x%3=1 ∨ x%3=2 by omega) with h | h <;> norm_num [h]

theorem coefficients (d r : ℕ) (hr : r>0) :
    ∃ w : ℕ, ∃ a b : ℤ, baseA d r=3^w*a ∧ baseB d=3^w*b ∧
      (b%3≠0 → w%2=0) ∧ (b%3=0 → a%3≠0) := by
  obtain ⟨s,x,hx,hx'⟩ := factor (d+1) (by omega)
  obtain ⟨t,y,hy,hy'⟩ := factor r hr
  push_cast at hx
  have hx2 : ((3:ℤ)^s*x)^2 = 3^(2*s)*x^2 := by
    rw [mul_pow,show 2*s=s*2 by omega,pow_mul]
  have hd : ((d:ℤ)^2+4)%3≠0 := by
    have hh : (d:ℤ)%3=0 ∨ (d:ℤ)%3=1 ∨ (d:ℤ)%3=2 := by omega
    rw [sq,Int.add_emod,Int.mul_emod]
    rcases hh with h | h | h <;> norm_num [h]
  by_cases h : 2*s ≤ 2+t
  · let a := (x^2-2*3^(2+t-2*s)*y*((d:ℤ)^2+1))*((d:ℤ)+2)^2
    let b := 2*((d:ℤ)^2+4)*x^2
    refine ⟨2*s,a,b,?_,?_,by omega,?_⟩
    · unfold baseA a
      rw [hx,hy,hx2]
      have hh : (3:ℤ)^(2*s)*3^(2+t-2*s) = 3^(2+t) := by rw [←pow_add]; congr 1; omega
      rw [pow_add] at hh
      linear_combination (2*y*((d:ℤ)^2+1)*((d:ℤ)+2)^2)*hh
    · unfold baseB b
      rw [hx,hx2]
      ring
    · unfold b
      rw [Int.mul_emod,Int.mul_emod 2, residue_pow x hx']
      rcases (show ((d:ℤ)^2+4)%3=1 ∨ ((d:ℤ)^2+4)%3=2 by omega) with h1 | h1 <;>
        norm_num [h1]
  · let a := (3^(2*s-(2+t))*x^2-2*y*((d:ℤ)^2+1))*((d:ℤ)+2)^2
    let b := 2*((d:ℤ)^2+4)*3^(2*s-(2+t))*x^2
    refine ⟨2+t,a,b,?_,?_,?_,?_⟩
    · unfold baseA a
      rw [hx,hy,hx2]
      have hh : (3:ℤ)^(2+t)*3^(2*s-(2+t))=3^(2*s) := by rw [←pow_add]; congr 1; omega
      rw [pow_add] at hh
      linear_combination (-x^2*((d:ℤ)+2)^2)*hh
    · unfold baseB b
      rw [hx,hx2]
      have hh : (3:ℤ)^(2+t)*3^(2*s-(2+t))=3^(2*s) := by rw [←pow_add]; congr 1; omega
      linear_combination (-2*((d:ℤ)^2+4)*x^2)*hh
    · have hb : b%3=0 := by
        unfold b
        rw [show 2*s-(2+t) = (2*s-(2+t)-1)+1 by omega,pow_succ]
        exact Int.emod_eq_zero_of_dvd ⟨2*((d:ℤ)^2+4)*3^(2*s-(2+t)-1)*x^2,by ring⟩
      omega
    · intro _
      have h3 : (d:ℤ)%3=2 := by
        rw [show s=(s-1)+1 by omega,pow_succ] at hx
        have hdvd : (3:ℤ) ∣ (d:ℤ)+1 := ⟨3^(s-1)*x,by linear_combination hx⟩
        omega
      have hc : ((d:ℤ)^2+1)%3=2 := by rw [sq,Int.add_emod,Int.mul_emod,h3]; decide
      have hv : ((d:ℤ)+2)^2%3=1 := residue_pow _ (by omega)
      have hp : (3:ℤ)^(2*s-(2+t))%3=0 := by
        rw [show 2*s-(2+t)=(2*s-(2+t)-1)+1 by omega,pow_succ]
        omega
      unfold a
      rw [Int.mul_emod,Int.sub_emod,Int.mul_emod (3^(2*s-(2+t))),Int.mul_emod (2*y),Int.mul_emod 2,hc,hv,hp]
      rcases (show y%3=1 ∨ y%3=2 by omega) with h1|h1 <;> norm_num [h1]

theorem scale_norm {P : ℤ[X]} (s : ℤ) (hs : s≠0)
    (hn : CenterDegree.norm P) : CenterDegree.norm (P.comp (C (s^2)*X)) := by
  obtain ⟨G,H,hP⟩ := hn
  let T := C (s^2)*X
  have ht : T.natDegree=1 := natDegree_C_mul_X _ (pow_ne_zero _ hs)
  have hd : (P.comp T).natDegree=P.natDegree := by rw [natDegree_comp,ht,mul_one]
  refine ⟨C s ^ (P.natDegree%2)*G.comp T,C s ^ ((P.natDegree+1)%2)*H.comp T,?_⟩
  change P.comp T = X^((P.comp T).natDegree%2)*_ - 2*X^(((P.comp T).natDegree+1)%2)*_
  rw [hd]
  have hc := congrArg (fun p : ℤ[X] => p.comp T) hP
  simp only [sub_comp,mul_comp,pow_comp,X_comp] at hc
  rw [show (2:ℤ[X])=C 2 by norm_num, C_comp] at hc
  rw [hc]
  unfold T
  rw [show C (2:ℤ) = (2 : ℤ[X]) by norm_num]
  rw [map_pow]
  ring

def reduction (P : ℤ[X]) (d r : ℕ) : Prop :=
  ∀ (w : ℕ) (a b : ℤ), baseA d r=3^w*a → baseB d=3^w*b →
    test (P.comp (C ((((d:ℤ)+1)*((d:ℤ)+2))^2)*X)) a b (w%2)

theorem mixed {P : ℤ[X]} {d r : ℕ} (hr : r>0) (h : reduction P d r) :
    ¬ CenterDegree.norm P := by
  intro hn
  obtain ⟨w,a,b,ha,hb,hu,hv⟩ := coefficients d r hr
  exact obstruction (h w a b ha hb) (by omega) hu hv
    (scale_norm _ (by positivity) hn)

open Matrix
open D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation

theorem irrational {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ht : G.IsAcyclic) (h : (diminishedSomborMatrix G).IsHermitian)
    (D : ℕ) (hD : 0 < D) (i j : Fin n) (he : G.Adj i j) (q : ℕ)
    (hw : D ^ 2 * (G.degree i ^ 2 + G.degree j ^ 2) =
      2 * (G.degree i + G.degree j) ^ 2 * q)
    (P : ℤ[X]) (k : ℕ) (hp : P.Monic) (h0 : P.coeff 0 ≠ 0)
    (hc : (∏ i, (X - C ((D:ℝ) / Real.sqrt 2 * h.eigenvalues i))) =
      (X:ℝ[X])^k * (P.map (algebraMap ℤ ℝ)).comp (X^2))
    (d r : ℕ) (hr : r>0) (hred : reduction P d r) :
    Irrational (diminishedSomborEnergy G) := by
  by_contra hn
  exact mixed hr hred (ForestTransfer.norm_form_div_sqrt G ht h hn D hD i j he q hw P k hp h0 hc)

#print axioms coefficients
#print axioms obstruction
#print axioms scale_norm
#print axioms mixed
#print axioms irrational
end MixedLift
