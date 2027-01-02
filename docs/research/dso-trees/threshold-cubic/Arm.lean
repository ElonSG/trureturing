import Threshold

namespace Threshold

def arm (x : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => x
  | 2 => x^2-10
  | n+3 => x*arm x (n+2)-9*arm x (n+1)

theorem base (n : ℕ) : arm 10 (n+1) = 10*9^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => norm_num [arm]
    | 1 => norm_num [arm]
    | n+2 =>
      rw [arm,ih (n+1) (by omega),ih n (by omega),pow_succ,pow_succ]
      ring

theorem variation (d : ℤ) (hd : 3 ∣ d) (n : ℕ) :
    ∃ g : ℤ, arm (10+d) (n+2) = arm 10 (n+2) + d*g ∧ g%3=2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      refine ⟨20+d,?_,by omega⟩
      rw [arm,arm]
      ring
    | 1 =>
      refine ⟨281+30*d+d^2,?_,?_⟩
      · norm_num [arm]
        ring
      · obtain ⟨u,hu⟩ := hd
        rw [hu,show 281+30*(3*u)+(3*u)^2=281+3*(30*u+3*u^2) by ring]
        omega
    | n+2 =>
      obtain ⟨g,hg,eg⟩ := ih (n+1) (by omega)
      obtain ⟨f,hf,_⟩ := ih n (by omega)
      refine ⟨arm 10 (n+3)+(10+d)*g-9*f,?_,?_⟩
      · rw [arm.eq_4 (10+d) (n+1),arm.eq_4 10 (n+1),hg,hf]
        ring
      · rw [base,show (9:ℤ)^(n+2)=9^n*9^2 by rw [pow_add]]
        obtain ⟨u,hu⟩ := hd
        rw [hu,show 10*(9^n*9^2)+(10+3*u)*g-9*f=g+3*(270*9^n+(3+u)*g-3*f) by ring]
        omega

theorem short (j n : ℕ) (hj : 1 ≤ j) (h : n ≤ j) :
    ∃ w : ℤ, arm (10+3^(2*j+1)) (n+1)=3^(2*n)*w ∧
        (n=j → w%9=7) ∧ (n<j → w%27=10) := by
  cases n with
  | zero =>
    refine ⟨10+3^(2*j+1),by simp [arm],?_,?_⟩
    · intro hj
      omega
    · intro hj
      rw [show 2*j+1=3+(2*j-2) by omega,pow_add]
      norm_num
  | succ n =>
    obtain ⟨g,hg,eg⟩ := variation (3^(2*j+1)) (by exact dvd_pow_self _ (by omega)) n
    rw [hg,base,show (9:ℤ) = 3^2 by norm_num,←pow_mul,
      show 2*j+1=2*(n+1)+(2*(j-(n+1))+1) by omega,pow_add]
    refine ⟨10+3^(2*(j-(n+1))+1)*g,by ring,?_,?_⟩
    · intro he
      rw [he, Nat.sub_self]
      norm_num
      omega
    · intro he
      rw [show 2*(j-(n+1))+1=3+2*(j-(n+1)-1) by omega,pow_add]
      norm_num
      rw [mul_assoc]
      omega

theorem long (j n : ℕ) (h : j < n) :
    ∃ w : ℤ, arm (10+3^(2*j+1)) (n+1)=3^(2*j+1)*w ∧ w%3=2 := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨g,hg,eg⟩ := variation (3^(2*j+1)) (by exact dvd_pow_self _ (by omega)) n
    rw [hg,base,show (9:ℤ) = 3^2 by norm_num,←pow_mul,
      show 2*(n+1)=2*j+1+(2*(n-j)+1) by omega,pow_add]
    refine ⟨10*3^(2*(n-j)+1)+g,by ring,?_⟩
    rw [pow_succ]
    have h3 : (10:ℤ)*(3^(2*(n-j))*3)=3*(10*3^(2*(n-j))) := by ring
    rw [h3]
    omega

def numerator (x a b u v : ℤ) : ℤ := 25*x*a*b-26*(u*b+a*v)

theorem mature (x a b u v : ℤ) (hx : x%27=10)
    (ha : a%27=10) (hb : b%27=10) (hu : u%27=10) (hv : v%27=10) :
    numerator x a b u v % 27 = 9 := by
  unfold numerator
  simp only [Int.sub_emod,Int.add_emod,Int.mul_emod,Int.emod_emod,hx,ha,hb,hu,hv]
  decide

theorem immediate (x a b u v : ℤ) (hx : x%9=1)
    (ha : a%9=1) (hb : b%9=7) (hu : u%9=1) (hv : v%9=1) :
    numerator x a b u v % 9 = 3 := by
  unfold numerator
  simp only [Int.sub_emod,Int.add_emod,Int.mul_emod,Int.emod_emod,hx,ha,hb,hu,hv]
  decide

theorem longer (x a b u v : ℤ) (hx : x%3=1)
    (ha : a%3=1 ∨ a%3=2) (hb : b%3=2)
    (hu : u%3=0 ∨ (a%3=1 ∧ u%3=1)) (hv : v%3=0) :
    numerator x a b u v % 3 ≠ 0 := by
  unfold numerator
  simp only [Int.sub_emod,Int.add_emod,Int.mul_emod,Int.emod_emod,hx,hb,hv]
  rcases hu with e|⟨h,e⟩
  · rcases ha with h|h <;> norm_num [h,e]
  · norm_num [h,e]

end Threshold
#print axioms Threshold.short
#print axioms Threshold.long
