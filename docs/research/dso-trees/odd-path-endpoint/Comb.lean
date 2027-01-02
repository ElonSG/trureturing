import ArmParity

namespace OddComb
open BinaryPath Polynomial

noncomputable def G : ℕ → R
  | 0 => 1
  | 1 => 1+X
  | n+2 => (1+X)*G (n+1)+X*G n

theorem oddEven (k : ℕ) :
    G (2*k+1)=(1+X)*G k^2 ∧ G (2*k+2)=G (k+1)^2+X*G k^2 := by
  induction k with
  | zero =>
    simp [G,pow_two]
  | succ k ih =>
    have odd : G (2*(k+1)+1)=(1+X)*G (k+1)^2 := by
      rw [show 2*(k+1)+1=2*k+1+2 by omega,G,ih.1,ih.2]
      linear_combination (X*(1+X)*G k^2)*two_zero
    refine ⟨odd,?_⟩
    rw [show 2*(k+1)+2=2*k+2+2 by omega,G,
      show 2*k+2+1=2*(k+1)+1 by omega,odd,ih.2,G.eq_3 k]
    linear_combination -(X*(1+X)*G k*G (k+1))*two_zero

/-- The two ends each have one more leaf than in the uniform path. -/
noncomputable def H (m : ℕ) : R :=
  G (2*m+3)+2*X*G (2*m+2)+X^2*G (2*m+1)

theorem factor (m : ℕ) : H m=(1+X)*(G (m+1)+X*G m)^2 := by
  unfold H
  rw [show 2*m+3=2*(m+1)+1 by omega,(oddEven (m+1)).1,(oddEven m).1]
  linear_combination (X*G (2*m+2)-(1+X)*X*G (m+1)*G m)*two_zero

theorem constantG (k : ℕ) : (G k).eval 0 = 1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [G]
    | 1 => simp [G]
    | k+2 => simp [G,ih (k+1) (by omega)]

theorem arms (m : ℕ) (s : List ℕ) (hs : ∀ n ∈ s, 2 ≤ n)
    (h : IsSquare (H m * (s.map (fun n => M (n-1))).prod)) :
    ∀ i : ℕ, Even (s.count (2*i+3) + if 2*i+3=3 then 1 else 0) := by
  let q := G (m+1)+X*G m
  have hq : q ≠ 0 := by
    intro he
    have he' := congrArg (eval 0) he
    simp [q, constantG] at he'
  have hy : IsSquare (M (4-2) * (s.map (fun n => M (n-1))).prod) := by
    have he : M (4-2) = 1+X := by norm_num [M]
    rw [factor] at h
    rw [he]
    let r := (1+X) * (s.map (fun n => M (n-1))).prod
    have hd : derivative r = 0 := by
      obtain ⟨f,hf⟩ := h
      have hh : q^2*r = f^2 := by rw [sq f,←hf]; unfold q r; ring
      have hg := congrArg derivative hh
      rw [derivative_mul, derivative_sq,derivative_sq,
        show C (2:F) = 0 by rw [show (2:F)=0 by decide,map_zero]] at hg
      simp only [zero_mul,zero_add] at hg
      exact eq_zero_of_ne_zero_of_mul_left_eq_zero (pow_ne_zero _ hq) hg
    obtain ⟨v,hv,hvr⟩ := reduction s hs
    have he' : r=v^2*((0::indices s).map L).prod := by
      rw [List.map_cons,List.prod_cons, show L 0=1+X by norm_num [L,M]]
      unfold r
      rw [hvr]
      ring
    rw [he',derivative_mul,derivative_sq,
      show C (2:F) = 0 by rw [show (2:F)=0 by decide,map_zero]] at hd
    simp only [zero_mul,zero_add] at hd
    have hsquare : IsSquare (((0::indices s).map L).prod) :=
      (square_path_product _).mpr ((derivative_count _).mp
        (eq_zero_of_ne_zero_of_mul_left_eq_zero (pow_ne_zero _ hv) hd))
    change IsSquare r
    rw [he']
    exact (show IsSquare (v^2) from ⟨v,sq v⟩).mul hsquare
  exact multiplicity s hs 4 (by decide) (by decide) hy

end OddComb
#print axioms OddComb.arms
