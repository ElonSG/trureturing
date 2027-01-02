import ArmReduction
import DominantStar

namespace MixedSpider
open Polynomial SpiderThree
noncomputable section

private abbrev R : F[X] := X^2-1
private def short (k : ℕ) : F := if k=0 then 1 else 0

private theorem arm_long (k : ℕ) : arm (k+2) = X^k*R := by
  induction k with
  | zero => simp [arm]
  | succ k ih =>
    change X*arm (k+2) = X^(k+1)*R
    rw [ih,pow_succ']
    ring

private theorem arm_near (k : ℕ) : X*arm (k+1) = X^k*(R+C (short k)) := by
  cases k with
  | zero => simp [arm,short,sq]
  | succ k => rw [arm_long, pow_succ']; simp [short, mul_assoc]

/-- The list records the arm lengths after subtracting two.
Direct leaves are handled separately. -/
def countShort : List ℕ → F
  | [] => 0
  | k::ks => short k + countShort ks

def free : List ℕ → F[X]
  | [] => 1
  | k::ks => arm (k+2) * free ks

def center : List ℕ → F[X]
  | [] => X
  | k::ks => arm (k+2) * center ks - arm (k+1) * free ks

theorem free_formula (ks : List ℕ) :
    free ks = X^ks.sum * R^ks.length := by
  induction ks with
  | nil => simp [free]
  | cons k ks ih =>
    rw [free,arm_long,ih,List.sum_cons,List.length_cons,pow_add,pow_succ]
    ring

private theorem center_aux (ks : List ℕ) :
    X*R*center ks =
    X^ks.sum * R^ks.length * ((X^2-C (ks.length:F))*R-C (countShort ks)) := by
  induction ks with
  | nil => simp [center,countShort];ring
  | cons k ks ih =>
    rw [center,arm_long,free_formula,List.sum_cons,List.length_cons,pow_add,pow_succ,
      countShort,Nat.cast_add,Nat.cast_one,map_add,map_one,map_add]
    calc
      _ = (X^k*R)*(X*R*center ks)-(X*arm (k+1))*R*(X^ks.sum*R^ks.length) := by ring
      _ = _ := by rw [ih,arm_near];ring

/-- For center degree one modulo three and 3 exactly dividing d+2,
the r direct leaves become isolated and every other center edge survives. -/
theorem center_formula (r : ℕ) (ks : List ℕ) (hb : 0 < ks.length)
    (hd : (r+ks.length)%3=1) :
    X*(X^r*center ks) = X^(r+ks.sum)*R^(ks.length-1)*
      (R^2+C (r:F)*R-C (countShort ks)) := by
  have hr : (r:F)+(ks.length:F) = 1 := by
    rw [←Nat.cast_add,←ZMod.natCast_mod,hd,Nat.cast_one]
  have hR : (R:F[X]) ≠ 0 := by
    intro h
    have hz := congrArg (fun f : F[X] => f.eval 0) h
    simp [R] at hz
  apply mul_left_cancel₀ hR
  have he : (X^2-C (ks.length:F)) = R+C (r:F) := by
    rw [show (ks.length:F) = 1-(r:F) by rw [←hr];ring,map_sub,map_one]
    ring
  calc
    _ = X^r*(X*R*center ks) := by ring
    _ = _ := by rw [center_aux,he,show R^ks.length = R^(ks.length-1)*R by
      rw [←pow_succ,show ks.length-1+1=ks.length by omega]];ring


/-- The four squared weights are ordered as direct, center, internal and terminal.
If d is zero modulo three use D = 6(d+1)(d+2). -/
theorem weights_zero (d : ℕ) (hd : d%3=0) :
    let x := (d:F)
    (18*(x+2)^2*(x^2+1),18*(x+1)^2*(x^2+4),
        9*(x+1)^2*(x+2)^2,10*(x+1)^2*(x+2)^2) = (0,0,0,1) := by
  have hx : (d:F)=0 := by rw [←ZMod.natCast_mod,hd,Nat.cast_zero]
  dsimp only
  rw [hx]
  decide +kernel

/-- For d+2=3v use D = 2(d+1)(d+2). -/
theorem weights_one (d v : ℕ) (hd : d+2=3*v) :
    let x := (d:F)
    (2*(x+2)^2*(x^2+1),2*(x+1)^2*(x^2+4),
        (x+1)^2*(x+2)^2,10*(x+1)^2*(v:F)^2) = (0,1,0,(v:F)^2) := by
  have hx : (d:F)=1 := by rw [←ZMod.natCast_mod,show d%3=1 by omega,Nat.cast_one]
  dsimp only
  rw [hx]
  have a : (2:F)*(1+2)^2*(1^2+1)=0 := by decide +kernel
  have b : (2:F)*(1+1)^2*(1^2+4)=1 := by decide +kernel
  have c : ((1:F)+1)^2*(1+2)^2=0 := by decide +kernel
  have e : (10:F)*(1+1)^2=1 := by decide +kernel
  rw [a,b,c,e,one_mul]

/-- For d+1=3v use D = 2(d+1)(d+2). -/
theorem weights_two (d v : ℕ) (hd : d+1=3*v) :
    let x := (d:F)
    (2*(x+2)^2*(x^2+1),2*(x+1)^2*(x^2+4),
        (x+1)^2*(x+2)^2,10*(x+2)^2*(v:F)^2) = (1,0,0,(v:F)^2) := by
  have hx : (d:F)=2 := by rw [←ZMod.natCast_mod,show d%3=2 by omega,Nat.cast_ofNat]
  dsimp only
  rw [hx]
  have a : (2:F)*(2+2)^2*(2^2+1)=1 := by decide +kernel
  have b : (2:F)*(2+1)^2*(2^2+4)=0 := by decide +kernel
  have c : ((2:F)+1)^2*(2+2)^2=0 := by decide +kernel
  have e : (10:F)*(2+2)^2=1 := by decide +kernel
  rw [a,b,c,e,one_mul]

theorem terminal_weight (v : ℕ) : (v:F)^2 = if 3 ∣ v then 0 else 1 := by
  by_cases h : 3 ∣ v
  · rw [ite_eq_left h,(ZMod.natCast_eq_zero_iff v 3).mpr h,zero_pow (by decide : 2 ≠ 0)]
  · rw [ite_eq_right h]
    have ht : (v:F) ≠ 0 := mt (ZMod.natCast_eq_zero_iff v 3).mp h
    exact (show ∀ x : F, x ≠ 0 → x^2=1 by decide +kernel) (v:F) ht

#print axioms center_formula
#print axioms weights_zero
#print axioms weights_one
#print axioms weights_two
#print axioms terminal_weight
end
end MixedSpider
