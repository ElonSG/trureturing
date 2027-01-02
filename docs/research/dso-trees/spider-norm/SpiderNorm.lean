import NormFactor
import EvenScale

namespace ForestTransfer
open Matrix Polynomial
open D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation

theorem norm_form_div_sqrt {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ht : G.IsAcyclic) (h : (diminishedSomborMatrix G).IsHermitian)
    (hen : ¬Irrational (diminishedSomborEnergy G))
    (D : ℕ) (hD : 0 < D) (i j : Fin n) (he : G.Adj i j) (q : ℕ)
    (hw : D ^ 2 * (G.degree i ^ 2 + G.degree j ^ 2) =
      2 * (G.degree i + G.degree j) ^ 2 * q)
    (P : ℤ[X]) (d : ℕ) (hp : P.Monic) (h0 : P.coeff 0 ≠ 0)
    (hc : (∏ i, (X - C ((D:ℝ) / Real.sqrt 2 * h.eigenvalues i))) =
      (X:ℝ[X])^d * (P.map (algebraMap ℤ ℝ)).comp (X^2)) :
    ∃ A B : ℤ[X], P = X^(P.natDegree%2) * A^2 - 2 * X^((P.natDegree+1)%2) * B^2 := by
  have hdeg : 0 < G.degree i := (G.degree_pos_iff_exists_adj i).mpr ⟨j, he⟩
  obtain ⟨m, hm⟩ := ForestParity.even_scale hdeg hw
  have hpos : 0 < m := by omega
  have hscale : (D : ℝ) / Real.sqrt 2 = (m:ℝ) * Real.sqrt 2 := by
    rw [hm, Nat.cast_mul, Nat.cast_ofNat, div_eq_iff (by positivity), mul_assoc,
      ← sq, Real.sq_sqrt (by norm_num), mul_comm]
  rw [hscale] at hc
  exact norm_form G ht h hen m hpos P d hp h0 hc

theorem constant_obstruction {P : ℤ[X]}
    (h : ∃ A B : ℤ[X], P = X^(P.natDegree%2) * A^2 - 2 * X^((P.natDegree+1)%2) * B^2) :
    ∃ t : ℤ, (-1) ^ P.natDegree * P.coeff 0 = 2 ^ (P.natDegree%2) * t^2 := by
  obtain ⟨A,B,h⟩ := h
  have h0 := congrArg (Polynomial.eval (0:ℤ)) h
  rw [← coeff_zero_eq_eval_zero] at h0
  simp only [eval_sub,eval_mul,eval_pow,eval_X,eval_ofNat] at h0
  rcases Nat.even_or_odd P.natDegree with he | ho
  · refine ⟨A.eval 0,?_⟩
    have hh : P.natDegree%2 = 0 := Nat.even_iff.mp he
    have hh' : (P.natDegree+1)%2 = 1 := by omega
    rw [he.neg_one_pow, h0, hh,hh']
    simp
  · refine ⟨B.eval 0,?_⟩
    have hh : P.natDegree%2 = 1 := Nat.odd_iff.mp ho
    have hh' : (P.natDegree+1)%2 = 0 := by omega
    rw [ho.neg_one_pow,h0,hh,hh']
    simp

private lemma not_square_13 (a b : ℤ) (h : (a^2-24*b^2)%13=0) :
    a%13=0 ∧ b%13=0 := by
  let x : Fin 13 := ⟨(a%13).toNat, by omega⟩
  let y : Fin 13 := ⟨(b%13).toNat, by omega⟩
  have hxy : ((x.val:ℤ)^2-24*(y.val:ℤ)^2)%13=0 := by
    have hx : (x.val:ℤ) = a%13 := by unfold x;dsimp;omega
    have hy : (y.val:ℤ) = b%13 := by unfold y;dsimp;omega
    rw [hx,hy]
    simpa only [sq,Int.sub_emod, Int.mul_emod, Int.emod_emod] using h
  have rule : ∀ x y : Fin 13, ((x.val:ℤ)^2-24*(y.val:ℤ)^2)%13=0 →
      x.val=0 ∧ y.val=0 := by decide +kernel
  have hz := rule x y hxy
  unfold x y at hz
  dsimp at hz
  omega

theorem obstruction_12 {P : ℤ[X]} (hm : Even P.natDegree)
    (h : P.eval 12 % 169 = 65) :
    ¬ ∃ A B : ℤ[X], P = X^(P.natDegree%2) * A^2 - 2 * X^((P.natDegree+1)%2) * B^2 := by
  rintro ⟨A,B,he⟩
  have hh : P.natDegree%2 = 0 := Nat.even_iff.mp hm
  have hh' : (P.natDegree+1)%2 = 1 := by omega
  have hz : P.eval 12 = A.eval 12 ^ 2 - 24 * B.eval 12 ^ 2 := by
    have hc := congrArg (Polynomial.eval (12:ℤ)) he
    rw [hh,hh'] at hc
    simpa using hc
  rw [hz] at h
  have hv := not_square_13 (A.eval 12) (B.eval 12) (by omega)
  obtain ⟨a,ha⟩ : 13 ∣ A.eval 12 := by omega
  obtain ⟨b,hb⟩ : 13 ∣ B.eval 12 := by omega
  rw [ha,hb] at h
  have hd : 169 ∣ (13*a)^2-24*(13*b)^2 := ⟨a^2-24*b^2, by ring⟩
  omega

#print axioms norm_form_div_sqrt
#print axioms constant_obstruction
#print axioms obstruction_12
end ForestTransfer
