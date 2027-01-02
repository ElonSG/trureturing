import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.RingTheory.Polynomial.RationalRoot
import D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Analysis.Matrix.Spectrum

set_option autoImplicit false
namespace TreeEnergy
open Polynomial Matrix
open D5.S3.Combinatorics.Graph.DiminishedSomborEnergyRefutation
attribute [local instance] IsAlgClosure.isAlgClosed
private abbrev K := ↥(algebraicClosure ℚ ℂ)
private noncomputable abbrev incl := (algebraicClosure ℚ ℂ).val

private theorem flip (x : ℝ) (q : ℚ) (hq : x^2 = (q : ℝ)) (hx : ¬ ∃ z : ℚ, x = z) :
    ∃ σ : K ≃ₐ[ℚ] K, ∃ r : K, incl r = (x : ℂ) ∧ σ r = -r := by
  have hr : (x : ℂ)^2 = (algebraMap ℚ ℂ) q := by simpa using congrArg Complex.ofReal hq
  let r : K := ⟨(x : ℂ),mem_algebraicClosure_iff'.mpr
    (IsIntegral.of_pow (by decide : 0 < 2) (by rw [hr]; exact isIntegral_algebraMap))⟩
  have hsep : IsSeparable ℚ r := Algebra.IsSeparable.isSeparable ℚ r
  have hn : r ∉ (⊥ : IntermediateField ℚ K) := by
    rw [IntermediateField.mem_bot]
    rintro ⟨z,hz⟩
    have h := congrArg incl hz
    change incl (algebraMap ℚ K z) = (x : ℂ) at h
    rw [AlgHom.commutes] at h
    exact hx ⟨z,by apply Complex.ofReal_injective; simpa using h.symm⟩
  obtain ⟨y,hy,hc⟩ := (notMem_iff_exists_ne_and_isConjRoot hsep
    (IsAlgClosed.splits _)).mp hn
  obtain ⟨σ,hσ⟩ := hc.symm.exists_algEquiv
  refine ⟨σ,r,rfl,?_⟩
  have hrr : r^2 = algebraMap ℚ K q := by
    apply (show Function.Injective incl from incl.injective)
    rw [map_pow,AlgHom.commutes]; exact hr
  have he : (σ r)^2 = r^2 := by rw [← map_pow,hrr,σ.commutes]
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left (by rw [hσ]; exact Ne.symm hy)


variable {n : ℕ}

private theorem switched (G : SimpleGraph (Fin n)) (ht : G.IsAcyclic)
    (A C : Matrix (Fin n) (Fin n) K)
    (ha : ∀ i j, A i j = A j i) (hc : ∀ i j, C i j = C j i)
    (hz : ∀ i j, ¬ G.Adj i j → A i j = 0)
    (hsq : ∀ i j, A i j ^ 2 = C i j ^ 2) :
    C.charpoly = A.charpoly := by
  classical
  have build (s : Finset (Fin n × Fin n)) : ∃ d : Fin n → K, (∀ i, d i * d i = 1) ∧
      ∀ p ∈ s, C p.1 p.2 = d p.1 * A p.1 p.2 * d p.2 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 1,by simp,by simp⟩
    | @insert e s _ ih =>
      obtain ⟨u,v⟩ := e
      obtain ⟨d,hd,h⟩ := ih
      by_cases he : C u v = d u * A u v * d v
      · refine ⟨d,hd,?_⟩
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl|h'
        · exact he
        · exact h _ h'
      have hw : C u v = -(d u * A u v * d v) := by
        apply (sq_eq_sq_iff_eq_or_eq_neg.mp ?_).resolve_left he
        rw [mul_pow,mul_pow,pow_two (d u),pow_two (d v),hd,hd,one_mul,mul_one,hsq]
      have huv : G.Adj u v := by
        by_contra hn
        specialize hz u v hn
        rw [hz,mul_zero,zero_mul] at hw he
        exact he (hw.trans neg_zero)
      let P := fun x => (G.deleteEdges {s(u,v)}).Reachable u x
      have hu : P u := SimpleGraph.Reachable.rfl
      have hv : ¬ P v := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp ht huv
      let g := fun i => if P i then -d i else d i
      refine ⟨g,fun i => by unfold g; split <;> simp [hd],?_⟩
      intro p hp
      obtain ⟨x,y⟩ := p
      rcases Finset.mem_insert.mp hp with e | hmem
      · cases e
        simpa [g,hu,hv] using hw
      have hh : C x y = d x * A x y * d y := h _ hmem
      change C x y = g x * A x y * g y
      by_cases hxy : G.Adj x y
      · by_cases hen : s(x,y) = s(u,v)
        · rcases Sym2.eq_iff.mp hen with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact (he hh).elim
          · rw [hc,ha] at hh
            exact (he (by rw [hh]; ac_rfl)).elim
        have hr : (G.deleteEdges {s(u,v)}).Adj x y :=
          SimpleGraph.deleteEdges_adj.mpr ⟨hxy,by simpa using hen⟩
        have hp : P x ↔ P y := ⟨fun hx => hx.trans hr.reachable,
          fun hy => hy.trans hr.symm.reachable⟩
        by_cases hx : P x
        · simp [g,hx,hp.mp hx,hh]
        · simp [g,hx,mt hp.mpr hx,hh]
      · rw [hh,hz x y hxy]
        simp
  obtain ⟨d,hd,hs⟩ := build Finset.univ
  have hm : C = diagonal d * A * diagonal d := by
    apply Matrix.ext; intro i j
    rw [mul_diagonal,diagonal_mul]
    exact hs (i,j) (Finset.mem_univ _)
  rw [hm,Matrix.charpoly_mul_comm,← mul_assoc,diagonal_mul_diagonal]
  simp [hd]

private theorem entry_alg (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i j : Fin n) :
    ∃ q : ℚ, (diminishedSomborMatrix G i j : ℂ)^2 = (q : ℂ) := by
  unfold diminishedSomborMatrix
  split
  · refine ⟨((G.degree i : ℚ)^2+(G.degree j : ℚ)^2) / ((G.degree i : ℚ)+(G.degree j : ℚ))^2,?_⟩
    rw [← Complex.ofReal_pow,div_pow,Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  · exact ⟨0,by simp⟩

private theorem permuteTree (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ht : G.IsAcyclic) (h : (diminishedSomborMatrix G).IsHermitian)
    (σ : K ≃ₐ[ℚ] K) :
    ∃ b : Fin n → K, (∀ i, incl (b i) = (h.eigenvalues i : ℂ)) ∧
      Multiset.map (fun i => σ (b i)) Finset.univ.val =
        Multiset.map b Finset.univ.val := by
  let M := diminishedSomborMatrix G
  have alg (i j : Fin n) : (M i j : ℂ) ∈ algebraicClosure ℚ ℂ := by
    obtain ⟨q,hq⟩ := entry_alg G i j
    exact mem_algebraicClosure_iff'.mpr (IsIntegral.of_pow (by decide : 0 < 2)
      (by unfold M; rw [hq]; simpa using (isIntegral_algebraMap (R:=ℚ) (A:=ℂ) (x:=q))))
  let A : Matrix (Fin n) (Fin n) K := fun i j => ⟨_,alg i j⟩
  have inclA (i j) : incl (A i j) = (M i j : ℂ) := rfl
  have sym (i j) : A i j = A j i := by
    apply (show Function.Injective incl from incl.injective)
    rw [inclA,inclA]
    simp only [M,diminishedSomborMatrix,G.adj_comm,add_comm]
  have hz (i j) (hn : ¬ G.Adj i j) : A i j = 0 := by
    apply (show Function.Injective incl from incl.injective)
    simp only [inclA,M,diminishedSomborMatrix,ite_eq_right hn,Complex.ofReal_zero,map_zero]
  have hsq (i j) : A i j ^ 2 = (A.map σ i j)^2 := by
    obtain ⟨q,hq⟩ := entry_alg G i j
    have hrat : A i j ^ 2 = algebraMap ℚ K q := by
      apply (show Function.Injective incl from incl.injective)
      rw [map_pow,inclA,AlgHom.commutes]
      simpa using hq
    rw [Matrix.map_apply,← map_pow,hrat,σ.commutes]
  have hchar : A.charpoly.map σ.toAlgHom.toRingHom = A.charpoly := by
    rw [← Matrix.charpoly_map]
    exact switched G ht A (A.map σ) sym
      (fun i j => congrArg σ (sym i j)) hz hsq
  have he : A.charpoly.map incl.toRingHom =
      ∏ i, (X - C (h.eigenvalues i : ℂ)) := by
    have hf : A.map incl.toRingHom = M.map Complex.ofRealHom := by ext; rfl
    rw [← Matrix.charpoly_map,hf,Matrix.charpoly_map]
    unfold M
    rw [h.charpoly_eq,Polynomial.map_prod]
    simp
  have heq : (A.charpoly.roots.map incl) =
      Multiset.map (fun i => (h.eigenvalues i : ℂ)) Finset.univ.val := by
    have he' := congrArg Polynomial.roots he
    rw [(IsAlgClosed.splits _).roots_map,Polynomial.roots_prod _ _
      (by simp [Finset.prod_ne_zero_iff,Polynomial.X_sub_C_ne_zero])] at he'
    simpa using he'
  have hmem (i : Fin n) : ∃ z : K, incl z = (h.eigenvalues i : ℂ) := by
    have hh : (h.eigenvalues i : ℂ) ∈ A.charpoly.roots.map incl := by
      rw [heq]; exact Multiset.mem_map.mpr ⟨i,by simp,rfl⟩
    obtain ⟨z,_,hz⟩ := Multiset.mem_map.mp hh
    exact ⟨z,hz⟩
  choose b hb using hmem
  have hbr : A.charpoly.roots = Multiset.map b Finset.univ.val := by
    apply Multiset.map_injective (show Function.Injective incl from incl.injective)
    rw [heq]
    simp only [Multiset.map_map,Function.comp_def,hb]
  refine ⟨b,hb,?_⟩
  have hr := congrArg Polynomial.roots hchar
  rw [(IsAlgClosed.splits _).roots_map,hbr] at hr
  rw [Multiset.map_map] at hr
  exact hr


theorem irrational_of_irrational_eigenvalue_square (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (ht : G.IsAcyclic)
    (h : (diminishedSomborMatrix G).IsHermitian) (x : ℝ) (q : ℚ)
    (hx : 0 < x) (hq : x^2 = (q:ℝ)) (hn : Irrational x)
    (hj : ∃ i, h.eigenvalues i = x) :
    Irrational (diminishedSomborEnergy G) := by
  obtain ⟨σ,r,hr,hflip⟩ := flip x q hq (fun ⟨z,hz⟩ => hn.ne_rat z hz)
  obtain ⟨b,hb,hperm⟩ := permuteTree G ht h σ
  obtain ⟨j,hj⟩ := hj
  let a := h.eigenvalues
  let w : Fin n → K := fun i => if a i < 0 then -b i else b i
  rintro ⟨z,hz⟩
  change (z : ℝ) = ∑ i, |a i| at hz
  have he : (∑ i, w i) = algebraMap ℚ K z := by
    apply (show Function.Injective incl from incl.injective)
    rw [map_sum,AlgHom.commutes]
    have hw (i : Fin n) : incl (w i) = (|a i| : ℝ) := by
      unfold w
      split
      next hneg => rw [map_neg,hb,show h.eigenvalues i = a i from rfl,abs_of_neg hneg,Complex.ofReal_neg]
      next h => rw [hb,abs_of_nonneg (le_of_not_gt h)]
    simp_rw [hw]
    simpa using congrArg Complex.ofReal hz.symm
  have hσ := congrArg σ he
  rw [map_sum,σ.commutes] at hσ
  have hval : (∑ i, (incl (σ (w i))).re) = ∑ i, |a i| := by
    rw [← Complex.re_sum,← map_sum,hσ,AlgHom.commutes,← hz]
    simp
  have hsum : (∑ i, |(incl (σ (b i))).re|) = ∑ i, |a i| := by
    have h' := congrArg (fun s : Multiset K => (s.map fun x => |(incl x).re|).sum) hperm
    simp only [Multiset.map_map,Function.comp_def,hb,Complex.ofReal_re] at h'
    exact h'
  have hs : (∑ i, (incl (σ (w i))).re) < ∑ i, |(incl (σ (b i))).re| := by
    apply Finset.sum_lt_sum
    · intro i _
      simp only [w]
      split
      · rw [map_neg,map_neg,Complex.neg_re]
        exact neg_le_abs _
      · exact le_abs_self _
    · refine ⟨j,Finset.mem_univ _,?_⟩
      have hbj : b j = r := by
        apply (show Function.Injective incl from incl.injective)
        rw [hb,hj,hr]
      change a j = x at hj
      simp only [w,hj,hbj,not_lt.mpr hx.le,hflip,hr,ite_false,map_neg,Complex.neg_re,Complex.ofReal_re,abs_neg,abs_of_pos hx]
      linarith
  rw [hval,hsum] at hs
  exact (lt_irrefl _ hs)

#print axioms irrational_of_irrational_eigenvalue_square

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

private theorem hermitian (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (diminishedSomborMatrix G).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  ext i j
  simp only [Matrix.transpose_apply,diminishedSomborMatrix,G.adj_comm,add_comm]

private theorem arm_vec (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c u l : Fin n) (hcl : c ≠ l) (hu : G.neighborFinset u = {c,l})
    (hl : G.neighborFinset l = {u}) :
    let e := fun a b : Fin n => if b = a then (1:ℝ) else 0
    diminishedSomborMatrix G *ᵥ (e u + e l) =
      (Real.sqrt 5 / 3) • (e u + e l) +
        (Real.sqrt ((G.degree c:ℝ)^2 + 2^2) / ((G.degree c:ℝ)+2)) • e c := by
  have hDu : G.degree u = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree,hu]
    simp [hcl]
  have hDl : G.degree l = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree,hl]
    simp
  let e := fun a b : Fin n => if b = a then (1:ℝ) else 0
  have hunit (i j : Fin n) : (diminishedSomborMatrix G *ᵥ e i) j =
      diminishedSomborMatrix G j i := by simp [Matrix.mulVec,dotProduct,e]
  have h1 (i : Fin n) : G.Adj i u ↔ i = c ∨ i = l := by
    rw [G.adj_comm,← G.mem_neighborFinset,hu]
    simp
  have h2 (i : Fin n) : G.Adj i l ↔ i = u := by
    rw [G.adj_comm,← G.mem_neighborFinset,hl]
    simp
  have hcu : c ≠ u := by intro he; exact G.loopless.irrefl u ((h1 u).mpr (Or.inl he.symm))
  have hlu : l ≠ u := by intro he; exact G.loopless.irrefl u ((h1 u).mpr (Or.inr he.symm))
  change diminishedSomborMatrix G *ᵥ (e u + e l) = _
  funext i
  rw [Matrix.mulVec_add,Pi.add_apply,hunit,hunit]
  by_cases hi : i = c
  · subst i
    simp [diminishedSomborMatrix,h1,h2,hDu,hcl,hcu]
  by_cases hi' : i = u
  · subst i
    simp [diminishedSomborMatrix,h2,hDu,hDl,hlu.symm,hcu.symm]
    norm_num
  by_cases hi'' : i = l
  · subst i
    simp [diminishedSomborMatrix,h1,hDu,hDl,hlu,hcl.symm]
    norm_num
  simp [diminishedSomborMatrix,h1,h2,hi,hi',hi'']

theorem two_arms (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ht : G.IsAcyclic)
    (c u v l t : Fin n) (hcl : c ≠ l) (hct : c ≠ t) (hne : u ≠ v)
    (hu : G.neighborFinset u = {c,l}) (hl : G.neighborFinset l = {u})
    (hv : G.neighborFinset v = {c,t}) (htt : G.neighborFinset t = {v}) :
    Irrational (diminishedSomborEnergy G) := by
  have hp : (0:ℝ) < Real.sqrt 5 / 3 := by positivity
  have hq : (Real.sqrt 5 / 3)^2 = ((5/9:ℚ):ℝ) := by
    rw [div_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have hn : Irrational (Real.sqrt 5 / 3) := by
    have h := (show Nat.Prime 5 by decide).irrational_sqrt
    norm_num at h
    exact h.div_natCast (by decide : (3:ℕ) ≠ 0)
  apply irrational_of_irrational_eigenvalue_square G ht (hermitian G) _ _ hp hq hn
  let e := fun a b : Fin n => if b = a then (1:ℝ) else 0
  apply eigen_from_vector _ _ ((e u + e l) - (e v + e t))
  · intro hz
    have hh := congrFun hz u
    simp [e,hne] at hh
    have hut : u ≠ t := by
      intro eq
      have hbound : G.degree u = 2 := by rw [← G.card_neighborFinset_eq_degree,hu]; simp [hcl]
      rw [eq,← G.card_neighborFinset_eq_degree,htt] at hbound
      simp at hbound
    simp [hut] at hh
    split at hh <;> linarith
  · rw [Matrix.mulVec_sub,arm_vec G c u l hcl hu hl,arm_vec G c v t hct hv htt,
      add_sub_add_right_eq_sub,smul_sub]

private theorem no_square {m : ℕ} (hm : 0 < m) : ¬ IsSquare (m*(m^2+1)) := by
  intro h
  obtain ⟨a,ha⟩ := h
  have cop : (m^2+1).Coprime m := by
      have hh : m ∣ m^2 := dvd_pow_self _ (by decide)
      apply Nat.coprime_of_dvd
      intro p hp hp1 hp2
      have he := (Nat.dvd_add_iff_right (hp2.trans hh)).mpr hp1
      exact hp.not_dvd_one he
  have hu : IsUnit (gcd (m^2+1) m) := by
    change IsUnit (Nat.gcd _ _)
    rw [cop.gcd_eq_one]; exact isUnit_one
  obtain ⟨d,hd⟩ := exists_eq_pow_of_mul_eq_pow hu
    (show (m^2+1)*m = a^2 from (mul_comm _ _).trans (ha.trans (sq a).symm))
  rcases le_or_gt d m with h|h
  · have hh := Nat.pow_le_pow_left h 2
    omega
  · have hh := Nat.pow_le_pow_left h 2
    rw [Nat.succ_eq_add_one,add_sq] at hh
    omega

theorem star {m : ℕ} (hm : 0 < m) (c : Fin (m+1)) :
    Irrational (diminishedSomborEnergy (SimpleGraph.starGraph c)) := by
  let G := SimpleGraph.starGraph c
  let x := Real.sqrt ((m : ℝ)*(m^2+1)) / (m+1)
  have hp : 0 < x := by unfold x; positivity
  have hq : x^2 = ((m*(m^2+1) / ((m:ℚ)+1)^2:ℚ):ℝ) := by
    unfold x
    rw [div_pow,Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  have hn : Irrational x := by
    have hs := irrational_sqrt_natCast_iff.mpr (no_square hm)
    have hh := hs.div_natCast (by omega : m+1 ≠ 0)
    simpa [x] using hh
  apply irrational_of_irrational_eigenvalue_square G
    (SimpleGraph.isTree_starGraph c).isAcyclic (hermitian G) _ _ hp hq hn
  let y : Fin (m+1) → ℝ := fun i => if i = c then Real.sqrt m else 1
  apply eigen_from_vector _ _ y
  · intro h
    have h0 := congrFun h c
    simp [y] at h0
    omega
  · funext i
    simp only [Matrix.mulVec,dotProduct,Pi.smul_apply,smul_eq_mul]
    have hd : G.degree c = m := by simp [G,SimpleGraph.degree_starGraph_center]
    let w := Real.sqrt ((m:ℝ)^2+1)/(m+1)
    have hsplit : x = Real.sqrt m * w := by
      unfold x w
      rw [Real.sqrt_mul (by positivity),mul_div_assoc]
    by_cases hi : i = c
    · subst i
      have hs : ∀ j, diminishedSomborMatrix G c j * y j = if j = c then 0 else w := by
        intro j
        by_cases he : j = c
        · subst j; simp [G,diminishedSomborMatrix]
        · have hj : G.degree j = 1 := SimpleGraph.degree_starGraph_of_ne_center he
          have ha : G.Adj c j := by simp [G,SimpleGraph.starGraph_adj,Ne.symm he]
          simp [diminishedSomborMatrix,hd,hj,ha,y,he,w]
      simp_rw [hs]
      have he : (∑ j : Fin (m+1), if j = c then 0 else w) = (m : ℝ) * w := by
        have hr (j : Fin (m+1)) : (if j = c then 0 else w) = w - (if j = c then w else 0) := by
          split <;> simp
        simp_rw [hr]
        rw [Finset.sum_sub_distrib]
        simp
        ring
      rw [he,hsplit]
      simp only [y,ite_true]
      rw [mul_assoc,mul_comm w,← mul_assoc,← pow_two,Real.sq_sqrt (by positivity)]
    · rw [Finset.sum_eq_single c]
      · have hi' : G.degree i = 1 := SimpleGraph.degree_starGraph_of_ne_center hi
        have ha : G.Adj i c := by simp [G,SimpleGraph.starGraph_adj,hi]
        simp [y,hi,diminishedSomborMatrix,ha,hi',hd,hsplit,w,add_comm,mul_comm]
      · intro j _ hj
        have hh : ¬ G.Adj i j := by simp [G,SimpleGraph.starGraph_adj,hi,hj]
        simp [diminishedSomborMatrix,hh]
      · simp

#print axioms star
#print axioms two_arms
end TreeEnergy
