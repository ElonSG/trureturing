import ArmTransfer
namespace TwinTransfer
open Matrix SimpleGraph
open D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation
set_option autoImplicit false
variable {n L : ℕ}

structure Pendant (G : SimpleGraph (Fin n)) (c : Fin n) (f : Fin L → Fin n) : Prop where
  inject : Function.Injective f
  clear : ∀ i, f i ≠ c
  adj : ∀ (v : Fin n) (i : Fin L), G.Adj v (f i) ↔
    (v = c ∧ i.val+1 = L) ∨ ∃ j : Fin L, v = f j ∧ (i.val+1 = j.val ∨ j.val+1 = i.val)

private theorem arm_degree {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {c : Fin n} {f : Fin L → Fin n} (hf : Pendant G c f) (hL : 2 ≤ L) (i : Fin L) :
    G.degree (f i) = if i.val = 0 then 1 else 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hi : i.val = 0
  · let j : Fin L := ⟨1,by omega⟩
    have he : G.neighborFinset (f i) = {f j} := by
      ext v
      rw [mem_neighborFinset,G.adj_comm,hf.adj,Finset.mem_singleton]
      constructor
      · rintro (⟨_,he⟩|⟨k,hk,hk'⟩)
        · omega
        exact hk.trans (congrArg f (Fin.ext (by unfold j;dsimp;omega)))
      exact fun h => Or.inr ⟨j,h,Or.inl (by simp [j,hi])⟩
    simp [he,hi]
  let j : Fin L := ⟨i.val-1,by omega⟩
  have hj : j.val+1=i.val := by dsimp [j];omega
  rw [ite_eq_right hi]
  by_cases ht : i.val+1=L
  · have he : G.neighborFinset (f i) = {f j,c} := by
      ext v
      rw [mem_neighborFinset,G.adj_comm,hf.adj,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro (⟨h,_⟩|⟨k,hk,hk'⟩)
        · exact Or.inr h
        exact Or.inl (hk.trans (congrArg f (Fin.ext (by omega))))
      rintro (h|h)
      · exact Or.inr ⟨j,h,Or.inr hj⟩
      exact Or.inl ⟨h,ht⟩
    simp [he,hf.clear]
  let k : Fin L := ⟨i.val+1,by omega⟩
  have hk : i.val+1=k.val := rfl
  have hne : f j ≠ f k := fun h => (show j.val ≠ k.val by omega) (congrArg Fin.val (hf.inject h))
  have he : G.neighborFinset (f i) = {f j,f k} := by
    ext v
    rw [mem_neighborFinset,G.adj_comm,hf.adj,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro (⟨_,h⟩|⟨z,hz,hz'⟩)
      · exact (ht h).elim
      rcases hz' with h|h
      · exact Or.inr (hz.trans (congrArg f (Fin.ext (by omega))))
      exact Or.inl (hz.trans (congrArg f (Fin.ext (by omega))))
    rintro (h|h)
    · exact Or.inr ⟨j,h,Or.inr hj⟩
    exact Or.inr ⟨k,h,Or.inl hk⟩
  simp [he,hne]


private theorem internal {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {c : Fin n} {f : Fin L → Fin n} (hf : Pendant G c f) (hL : 2 ≤ L) (i j : Fin L) :
    (3*Real.sqrt 2) * diminishedSomborMatrix G (f i) (f j) = TwinPath.realBand L i j := by
  have he : G.Adj (f i) (f j) ↔ i.val+1=j.val ∨ j.val+1=i.val := by
    rw [hf.adj]
    simp only [hf.clear, false_and, false_or,hf.inject.eq_iff,exists_eq_left']
    omega
  simp only [diminishedSomborMatrix,he,TwinPath.realBand,WeightedPath.band,Matrix.of_apply,arm_degree hf hL]
  by_cases hi : i.val+1=j.val
  · simp only [hi,true_or,ite_true,ite_eq_right (show i≠j by
      intro e; exact (by omega : ¬ i.val+1=i.val) (e ▸ hi)),TwinPath.weight]
    rw [ite_eq_right (by omega : ¬j.val=0)]
    by_cases hz : i.val=0
    · rw [ite_eq_left hz,ite_eq_left hz]
      norm_num
      rw [mul_assoc,← mul_div_assoc,← Real.sqrt_mul (by norm_num)]
      ring
    rw [ite_eq_right hz,ite_eq_right hz]
    norm_num
    rw [show (8:ℝ) = 2^2 * 2 by norm_num, Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
    nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))]
  · by_cases hj : j.val+1=i.val
    · simp only [hi,hj,or_true,ite_true,ite_false,ite_eq_right (show i≠j by
        intro e; exact (by omega : ¬ j.val+1=j.val) (e ▸ hj)),TwinPath.weight]
      rw [ite_eq_right (by omega : ¬i.val=0)]
      by_cases hz : j.val=0
      · rw [ite_eq_left hz,ite_eq_left hz]
        norm_num
        rw [mul_assoc,←mul_div_assoc,←Real.sqrt_mul (by norm_num)]
        ring
      rw [ite_eq_right hz,ite_eq_right hz]
      norm_num
      rw [show (8:ℝ) = 2^2 * 2 by norm_num, Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
      nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))]
    simp [hi,hj]

private theorem eigenvec {A : Matrix (Fin L) (Fin L) ℝ} {t : ℝ}
    (h : A.charpoly.IsRoot t) : ∃ x, x ≠ 0 ∧ A *ᵥ x = t • x := by
  rw [Polynomial.IsRoot.def,Matrix.eval_charpoly,Matrix.scalar_apply,← Matrix.exists_mulVec_eq_zero_iff] at h
  obtain ⟨x,hx,he⟩ := h
  refine ⟨x,hx,?_⟩
  rw [Matrix.sub_mulVec,sub_eq_zero] at he
  rw [← he]
  ext i
  rw [Matrix.mulVec_diagonal]
  rfl

private theorem eigen_from_vector {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (h : (diminishedSomborMatrix G).IsHermitian) (x : ℝ)
    (v : Fin n → ℝ) (hn : v ≠ 0) (hv : diminishedSomborMatrix G *ᵥ v = x • v) :
    ∃ i, h.eigenvalues i = x := by
  have hh : (diminishedSomborMatrix G).charpoly.IsRoot x := by
    rw [Polynomial.IsRoot.def,Matrix.eval_charpoly,Matrix.scalar_apply,
      ← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨v,hn,?_⟩
    ext i
    rw [Matrix.sub_mulVec,Pi.sub_apply,Matrix.mulVec_diagonal,hv]
    simp
  rw [Polynomial.IsRoot.def,h.charpoly_eq,Polynomial.eval_prod] at hh
  obtain ⟨i,_,heq⟩ := Finset.prod_eq_zero_iff.mp hh
  have hzero : x - h.eigenvalues i = 0 := by simpa using heq
  exact ⟨i,(sub_eq_zero.mp hzero).symm⟩

private theorem outside {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {c : Fin n} {f g : Fin L → Fin n} (hf : Pendant G c f) (hg : Pendant G c g)
    (hL : 2 ≤ L) (v : Fin n) (hv : ∀ i, v ≠ f i) (hv' : ∀ i, v ≠ g i) (i : Fin L) :
    diminishedSomborMatrix G v (f i) = diminishedSomborMatrix G v (g i) := by
  have h : G.Adj v (f i) ↔ G.Adj v (g i) := by
    simp only [hf.adj,hg.adj,hv,hv',false_and,exists_false,or_false]
  simp only [diminishedSomborMatrix,h,arm_degree hf hL,arm_degree hg hL]

private theorem linear_subspace {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {c : Fin n} {f g : Fin L → Fin n} (hf : Pendant G c f) (hg : Pendant G c g)
    (hL : 2 ≤ L) (hdis : ∀ i j, f i ≠ g j) :
    ∃ R : Matrix (Fin n) (Fin L) ℝ, (∀ x, x ≠ 0 → R *ᵥ x ≠ 0) ∧
      (3*Real.sqrt 2) • (diminishedSomborMatrix G * R) = R * TwinPath.realBand L := by
  let R : Matrix (Fin n) (Fin L) ℝ := Matrix.of fun v i =>
    (if v=f i then 1 else 0) - (if v=g i then 1 else 0)
  have left (i k : Fin L) : R (f i) k = if i=k then 1 else 0 := by
    simp [R,hf.inject.eq_iff,hdis]
  have right (i k : Fin L) : R (g i) k = -(if i=k then 1 else 0) := by
    simp [R,hg.inject.eq_iff,show ¬g i=f k from Ne.symm (hdis k i)]
  refine ⟨R,?_,?_⟩
  · intro x hx h
    apply hx
    funext i
    have he := congrFun h (f i)
    simpa [Matrix.mulVec,dotProduct,left] using he
  ext v i
  rw [Matrix.smul_apply,Matrix.mul_apply,Matrix.mul_apply,smul_eq_mul]
  have l : (∑ k, diminishedSomborMatrix G v k * R k i) =
      diminishedSomborMatrix G v (f i) - diminishedSomborMatrix G v (g i) := by
    simp only [R,Matrix.of_apply,mul_sub,mul_ite,mul_one,mul_zero,
      Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [l]
  by_cases hf' : ∃ j, v = f j
  · obtain ⟨j,rfl⟩ := hf'
    have hne : ¬ G.Adj (f j) (g i) := by simp [hg.adj,hdis,hf.clear]
    rw [show diminishedSomborMatrix G (f j) (g i) = 0 by
      unfold diminishedSomborMatrix;exact ite_eq_right hne,sub_zero,internal hf hL]
    simp [left]
  by_cases hg' : ∃ j, v = g j
  · obtain ⟨j,rfl⟩ := hg'
    have hne : ¬ G.Adj (g j) (f i) := by
      simp [hf.adj,hg.clear,fun t => Ne.symm (hdis t j)]
    rw [show diminishedSomborMatrix G (g j) (f i) = 0 by
      unfold diminishedSomborMatrix;exact ite_eq_right hne,zero_sub,mul_neg,internal hg hL]
    simp [right]
  push Not at hf' hg'
  rw [outside hf hg hL v hf' hg',sub_self,mul_zero]
  simp [R,hf',hg']

theorem twin_paths {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (ht : G.IsAcyclic)
    {c : Fin n} {f g : Fin L → Fin n} (hf : Pendant G c f) (hg : Pendant G c g)
    (hL : 2 ≤ L) (hdis : ∀ i j, f i ≠ g j) :
    Irrational (diminishedSomborEnergy G) := by
  have h : (diminishedSomborMatrix G).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    simp only [Matrix.transpose_apply,diminishedSomborMatrix,G.adj_comm,add_comm]
  obtain ⟨R,hR,he⟩ := linear_subspace hf hg hL hdis
  apply spectral_arms G ht h hL
  intro t ht
  obtain ⟨x,hx,hv⟩ := eigenvec ht
  apply eigen_from_vector h _ (R *ᵥ x) (hR x hx)
  have heq := congrArg (fun A => A *ᵥ x) he
  simp only [Matrix.smul_mulVec,← Matrix.mulVec_mulVec,hv,Matrix.mulVec_smul] at heq
  rw [div_eq_inv_mul,mul_smul,← heq,inv_smul_smul₀ (by positivity)]

#print axioms twin_paths
end TwinTransfer
