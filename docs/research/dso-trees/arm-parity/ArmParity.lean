import OddCounts

namespace BinaryPath
open Polynomial

def indices : List ℕ → List ℕ
  | [] => []
  | n::s => if n % 2 = 1 then ((n-3)/2)::indices s else indices s

theorem occurrences (s : List ℕ) (hs : ∀ n ∈ s, 2 ≤ n) (i : ℕ) :
    (indices s).count i = s.count (2*i+3) := by
  induction s with
  | nil => simp [indices]
  | cons n s ih =>
    have hn := hs n (by simp)
    have ht := ih (fun n hn => hs n (by simp [hn]))
    rw [indices]
    by_cases h : n%2=1
    · rw [ite_eq_left h]
      by_cases he : n = 2*i+3
      · rw [he,show (2*i+3-3)/2 = i by omega]
        simp [ht]
      · have hi : (n-3)/2 ≠ i := by omega
        simp [ht,he,hi]
    · rw [ite_eq_right h]
      have hi : n ≠ 2*i+3 := by omega
      simp [ht,hi]

theorem reduction (s : List ℕ) (hs : ∀ n ∈ s, 2 ≤ n) :
    ∃ q : R, q ≠ 0 ∧ ((s.map (fun n => M (n-1))).prod) =
      q^2 * ((indices s).map L).prod := by
  induction s with
  | nil => exact ⟨1,one_ne_zero,by simp [indices]⟩
  | cons n s ih =>
    obtain ⟨q,hq,he⟩ := ih (fun i hi => hs i (by simp [hi]))
    have hn := hs n (by simp)
    rw [indices,List.map_cons,List.prod_cons,he]
    by_cases h : n%2=1
    · rw [ite_eq_left h, List.map_cons,List.prod_cons]
      refine ⟨q,hq,?_⟩
      rw [L,show 2*((n-3)/2)+2=n-1 by omega]
      ring
    · rw [ite_eq_right h]
      by_cases hz : n=2
      · rw [hz,show 2-1=1 by decide,M,one_mul]
        exact ⟨q,hq,rfl⟩
      · let k := (n-4)/2
        have hm : n - 1 = 2*k+3 := by unfold k; omega
        have hp : M (k+1) ≠ 0 := by
          intro h
          have hz := constant (k+1)
          rw [h,eval_zero] at hz
          contradiction
        refine ⟨M (k+1)*q,mul_ne_zero hp hq,?_⟩
        rw [hm,(even_odd k).2]
        ring

/-- The binary shadow of the whole path with the two negative leaf edges
selected is a square exactly in the exceptional multiplicity pattern. -/
theorem multiplicity (s : List ℕ) (hs : ∀ n ∈ s, 2 ≤ n)
    (r : ℕ) (hr : 4 ≤ r) (he : Even r)
    (h : IsSquare (M (r-2) * (s.map (fun n => M (n-1))).prod)) :
    ∀ i : ℕ, Even (s.count (2*i+3) + if 2*i+3=r-1 then 1 else 0) := by
  obtain ⟨q,hq,hq'⟩ := reduction s hs
  let k := (r-4)/2
  have hkr : 2*k+2 = r-2 := by
    have := Nat.even_iff.mp he
    unfold k
    omega
  have hsquare : IsSquare (((k::indices s).map L).prod) := by
    rw [hq',←hkr,← show L k = M (2*k+2) from rfl] at h
    simp only [List.map_cons,List.prod_cons]
    have hd : derivative (L k * ((indices s).map L).prod) = 0 := by
      obtain ⟨f,hf⟩ := h
      rw [show L k * (q^2 * ((indices s).map L).prod) = q^2 * (L k * ((indices s).map L).prod) by ring] at hf
      have hg := congrArg derivative hf
      rw [← sq, derivative_sq, derivative_mul,derivative_sq,
          show C (2:F) = 0 by rw [show (2:F)=0 by decide,map_zero]] at hg
      simp only [zero_mul,zero_add] at hg
      exact eq_zero_of_ne_zero_of_mul_left_eq_zero (pow_ne_zero _ hq) hg
    exact (square_path_product (k::indices s)).mpr ((derivative_count (k::indices s)).mp hd)
  intro i
  have hh := (square_path_product _).mp hsquare i
  rw [List.count_cons, occurrences s hs] at hh
  have hi : (k=i) ↔ 2*i+3 = r-1 := by omega
  by_cases h : k=i
  · simp [h,hi.mp h] at hh ⊢
    exact hh
  · simp [h,mt hi.mpr h] at hh ⊢
    exact hh

end BinaryPath
#print axioms BinaryPath.multiplicity
