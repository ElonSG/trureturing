import Target

/-!
A counterexample to Richard P. Stanley's embedded saturation question,
MathOverflow 212368, revision 3.  The witness uses the ring of 2-adic integers.
The general projection lemma works for every scale at least two.

Original solution licensed under CC BY 4.0. Codex agents found the witness
and checked the reference. The coordinator formalized the quotient
obstruction, the finite dyadic example and the exact negation.
-/
namespace EmbeddedSaturation
open Ideal
noncomputable section

variable {R : Type} [CommRing R] (p : R)

abbrev I (n : ℕ) := Ideal.span ({p} : Set R) ^ n
abbrev Q (n : ℕ) := R ⧸ I p n
abbrev Big (n : ℕ) := Q p (n+n) × Q p n
abbrev Small := Q p 2 × Q p 1

theorem zero_iff (n : ℕ) (x : R) :
    Ideal.Quotient.mk (I p n) x = 0 ↔ p ^ n ∣ x := by
  rw [Ideal.Quotient.eq_zero_iff_mem,I,Ideal.span_singleton_pow,Ideal.mem_span_singleton]

theorem smul_class (n : ℕ) (a b : R) :
    a • Ideal.Quotient.mk (I p n) b = Ideal.Quotient.mk (I p n) (a*b) := rfl

theorem killed (n : ℕ) (x : Q p n) : p^n • x = 0 := by
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [smul_class,zero_iff]
  exact dvd_mul_right _ _

theorem strip [IsDomain R] {k m n : ℕ} (h : k+m = n) (hp : p ≠ 0)
    (x : Q p n) (hx : p^k • x = 0) : ∃ r : R, x = Ideal.Quotient.mk (I p n) (p^m*r) := by
  subst n
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [smul_class,zero_iff,pow_add] at hx
  obtain ⟨r,hr⟩ := (mul_dvd_mul_iff_left (pow_ne_zero k hp)).mp hx
  exact ⟨r,congrArg _ hr⟩

def project (n : ℕ) : Big p n →ₗ[R] Q p n × Q p n :=
  let red := Ideal.Quotient.factorₐ R
    (show I p (n+n) ≤ I p n from Ideal.pow_le_pow_right (by omega))
  LinearMap.prodMap red.toLinearMap (LinearMap.id : Q p n →ₗ[R] Q p n)

theorem proj (n : ℕ) (a b : R) :
    project p n (Ideal.Quotient.mk (I p (n+n)) a, Ideal.Quotient.mk (I p n) b) =
      (Ideal.Quotient.mk (I p n) a,Ideal.Quotient.mk (I p n) b) := rfl

theorem proj_surj (n : ℕ) : Function.Surjective (project p n) := by
  rintro ⟨a,b⟩
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
  exact ⟨_,proj p n a b⟩

def N (n : ℕ) := (project p n).ker

theorem ntype [IsDomain R] (n : ℕ) (hp : p ≠ 0) : Nonempty (Q p n ≃ₗ[R] N p n) := by
  let u : Big p n := (Ideal.Quotient.mk (I p (n+n)) (p^n),0)
  let f : R →ₗ[R] Big p n := LinearMap.toSpanSingleton R _ u
  have hker : f.ker = I p n := by
    ext a
    change f a = 0 ↔ a ∈ I p n
    have hz : a ∈ I p n ↔ p^n ∣ a := (zero_iff p n a).symm.trans Ideal.Quotient.eq_zero_iff_mem |>.symm
    rw [hz]
    change (a • Ideal.Quotient.mk (I p (n+n)) (p^n), a • (0 : Q p n)) = (0,0) ↔ _
    rw [Prod.mk.injEq,smul_zero,and_iff_left rfl,smul_class,zero_iff,pow_add]
    exact mul_dvd_mul_iff_right (pow_ne_zero n hp)
  have hr : f.range = N p n := by
    ext x
    obtain ⟨x,y⟩ := x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [N,LinearMap.mem_ker]
    constructor
    · rintro ⟨c,hc⟩
      have hu : project p n u = 0 := by
        change (Ideal.Quotient.mk (I p n) (p^n), (0 : Q p n)) = (0,0)
        rw [Prod.mk.injEq,zero_iff]
        exact ⟨dvd_refl _,rfl⟩
      rw [← hc]
      change project p n (c • u) = 0
      rw [map_smul,hu,smul_zero]
    · intro hv
      obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [proj] at hv
      change (_,_) = (0,0) at hv
      rw [Prod.mk.injEq, zero_iff] at hv
      obtain ⟨⟨r,rfl⟩,hb⟩ := hv
      exact ⟨r, by change (r • Ideal.Quotient.mk (I p (n+n)) (p^n),r • (0 : Q p n)) = _
                   rw [smul_class,mul_comm r,smul_zero,hb]⟩
  have e := LinearMap.quotKerEquivRange f
  rw [hker,hr] at e
  exact ⟨e⟩


theorem residue_killed (x : Q p 1) : p • x = 0 := by simpa using killed p 1 x

theorem pair_killed (x : Small p) : (p^2) • x = 0 := by
  exact Prod.ext (killed p 2 x.1) (by
    change p^2 • x.2 = 0
    rw [sq,mul_smul,residue_killed])

def cut (n : ℕ) (L : Submodule R (Big p n)) := (N p n).comap L.subtype

theorem line_image [IsDomain R] (n : ℕ) (hn : 2 ≤ n) (hp : p ≠ 0)
    (L : Submodule R (Big p n)) (hl : Nonempty (L ≃ₗ[R] Small p))
    (hv : Nonempty ((↥L ⧸ cut p n L) ≃ₗ[R] (Q p 1 × Q p 1))) (x : L) :
    ∃ a : R, project p n x.val = a • ((0,Ideal.Quotient.mk (I p n) (p^(n-1))) :
      Q p n × Q p n) := by
  obtain ⟨e⟩ := hl
  have hx : p^2 • x = 0 := e.injective (by rw [map_smul,map_zero,pair_killed])
  have hnx : p^n • x.val.1 = 0 := by
    obtain ⟨c,hc'⟩ := pow_dvd_pow p hn
    rw [hc',mul_comm,mul_smul]
    have hr : p^2 • x.val.1 = 0 := congrArg (fun t : L => t.val.1) hx
    rw [hr,smul_zero]
  obtain ⟨z,hz⟩ := strip p (k := n) (m := n) rfl hp _ hnx
  obtain ⟨g⟩ := hv
  have hm : p • x ∈ cut p n L := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
    apply g.injective
    rw [map_smul,map_zero]
    exact Prod.ext (residue_killed p _) (residue_killed p _)
  have ht : p^1 • x.val.2 = 0 := by
    rw [pow_one]
    have ht' : project p n (p • x.val) = 0 := hm
    exact congrArg Prod.snd ht'
  obtain ⟨a,ha⟩ := strip p (k:=1) (m:=n-1) (by omega : 1+(n-1)=n) hp _ ht
  refine ⟨a,?_⟩
  rw [← (show (x.val.1,x.val.2)=x.val from rfl),hz,ha,proj,Prod.smul_mk,smul_zero,smul_class,mul_comm a]
  exact Prod.ext ((zero_iff p n _).mpr (dvd_mul_right _ _)) rfl

/-- A locally split obstruction: if two elements map to the same line,
their images under any linear map killing the intersection are dependent. -/
theorem impossible [IsDomain R] (n : ℕ) (hn : 2 ≤ n) (hp : p ≠ 0) (hnu : ¬ IsUnit p)
    (L : Submodule R (Big p n)) (hl : Nonempty (L ≃ₗ[R] Small p))
    (hv : Nonempty ((↥L ⧸ cut p n L) ≃ₗ[R] (Q p 1 × Q p 1))) : False := by
  obtain ⟨g⟩ := hv
  let e := g.toLinearMap.comp (cut p n L).mkQ
  have hs : Function.Surjective e := g.surjective.comp (Submodule.Quotient.mk_surjective _)
  obtain ⟨x,hx⟩ := hs (1,0)
  obtain ⟨y,hy⟩ := hs (0,1)
  obtain ⟨a,ha⟩ := line_image p n hn hp L hl ⟨g⟩ x
  obtain ⟨b,hb⟩ := line_image p n hn hp L hl ⟨g⟩ y
  have hmem : b • x - a • y ∈ cut p n L := by
    change project p n (b • x.val - a • y.val) = 0
    rw [map_sub,map_smul,map_smul,ha,hb,smul_comm,sub_self]
  have he : e (b • x - a • y) = 0 := by
    change g ((cut p n L).mkQ _) = 0
    rw [show (cut p n L).mkQ (b • x - a • y) = 0 from
      (Submodule.Quotient.mk_eq_zero _).mpr hmem, map_zero]
  rw [map_sub,map_smul,map_smul,hx,hy] at he
  have ha0 : a • (1 : Q p 1) = 0 := by
    have hz := congrArg Prod.snd he
    simpa using hz
  have hd : p ∣ a := by
    have ha' := (zero_iff p 1 a).mp (by
      change a • Ideal.Quotient.mk (I p 1) (1 : R) = 0 at ha0
      rwa [smul_class,mul_one] at ha0)
    simpa using ha'
  obtain ⟨t,ht⟩ := hd
  have hkill : a • Ideal.Quotient.mk (I p n) (p^(n-1)) = 0 := by
    rw [smul_class,zero_iff,ht, mul_right_comm, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
    exact dvd_mul_right _ _
  have hxmem : x ∈ cut p n L := by
    change project p n x.val = 0
    rw [ha,Prod.smul_mk,smul_zero,hkill]
    rfl
  have hef : e x = 0 := by
    change g ((cut p n L).mkQ x) = 0
    rw [show (cut p n L).mkQ x = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hxmem,map_zero]
  have bad := congrArg Prod.fst (hx.symm.trans hef)
  have hu : p^1 ∣ 1 := (zero_iff p 1 1).mp (by rw [map_one]; exact bad)
  rw [pow_one] at hu
  exact hnu (isUnit_of_dvd_one hu)

/-- The Stanley pair exists, but no unscaled submodule has all three types. -/
theorem embedded_counterexample [IsDomain R]
    (n : ℕ) (hn : 2 ≤ n) (hp : p ≠ 0) (hnu : ¬ IsUnit p) :
    ∃ N₀ : Submodule R (Big p n),
      Nonempty (Q p n ≃ₗ[R] N₀) ∧
      Nonempty ((Big p n ⧸ N₀) ≃ₗ[R] (Q p n × Q p n)) ∧
      ¬ ∃ L : Submodule R (Big p n),
        Nonempty (L ≃ₗ[R] Small p) ∧
        Nonempty (↥(N₀.comap L.subtype) ≃ₗ[R] Q p 1) ∧
        Nonempty ((↥L ⧸ N₀.comap L.subtype) ≃ₗ[R] (Q p 1 × Q p 1)) := by
  refine ⟨N p n,ntype p n hp,⟨(project p n).quotKerEquivOfSurjective (proj_surj p n)⟩,?_⟩
  rintro ⟨L,hl,_,hv⟩
  exact impossible p n hn hp hnu L hl hv
end

end EmbeddedSaturation
namespace EmbeddedSaturation
open Ideal
open scoped Padic

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

theorem stanley_negative (n : ℕ) (hn : 2 ≤ n) :
    ∃ N₀ : Submodule ℤ_[2] (Big (2 : ℤ_[2]) n),
      Nonempty (Q (2 : ℤ_[2]) n ≃ₗ[ℤ_[2]] N₀) ∧
      Nonempty ((Big (2 : ℤ_[2]) n ⧸ N₀) ≃ₗ[ℤ_[2]]
        (Q (2 : ℤ_[2]) n × Q (2 : ℤ_[2]) n)) ∧
      ¬ ∃ L : Submodule ℤ_[2] (Big (2 : ℤ_[2]) n),
        Nonempty (L ≃ₗ[ℤ_[2]] Small (2 : ℤ_[2])) ∧
        Nonempty (↥(N₀.comap L.subtype) ≃ₗ[ℤ_[2]] Q (2 : ℤ_[2]) 1) ∧
        Nonempty ((↥L ⧸ N₀.comap L.subtype) ≃ₗ[ℤ_[2]]
          (Q (2 : ℤ_[2]) 1 × Q (2 : ℤ_[2]) 1)) := by
  have hspan : Ideal.span ({(2 : ℤ_[2])} : Set ℤ_[2]) = IsLocalRing.maximalIdeal ℤ_[2] := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    norm_cast
  have hp : (2 : ℤ_[2]) ≠ 0 := by
    exact_mod_cast (show (2 : ℕ) ≠ 0 by decide)
  have hnu : ¬ IsUnit (2 : ℤ_[2]) := by
    intro h
    have htop := hspan.symm.trans (Ideal.span_singleton_eq_top.mpr h)
    exact (IsLocalRing.maximalIdeal.isMaximal ℤ_[2]).ne_top htop
  exact embedded_counterexample 2 n hn hp hnu

theorem two_is_uniformizer :
    Ideal.span ({(2 : ℤ_[2])} : Set ℤ_[2]) = IsLocalRing.maximalIdeal ℤ_[2] := by
  rw [PadicInt.maximalIdeal_eq_span_p]
  norm_cast

example : IsDiscreteValuationRing ℤ_[2] := inferInstance

theorem finite_cyclic (n : ℕ) : Finite (Q (2 : ℤ_[2]) n) := by
  let f : ℤ_[2] →+* ZMod (2^n) := PadicInt.toZModPow n
  have hf : Function.Surjective f := by
    intro a
    refine ⟨(a.val : ℤ_[2]),?_⟩
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hk : RingHom.ker f = I (2 : ℤ_[2]) n := by
    unfold f I
    rw [PadicInt.ker_toZModPow]
    rw [Ideal.span_singleton_pow]
    norm_cast
  let e := (Ideal.quotEquivOfEq hk.symm).trans (f.quotientKerEquivOfSurjective hf)
  exact Finite.of_injective (⇑e) e.injective

theorem finite_residue :
    Finite (ℤ_[2] ⧸ IsLocalRing.maximalIdeal ℤ_[2]) := by
  have he : I (2 : ℤ_[2]) 1 = IsLocalRing.maximalIdeal ℤ_[2] := by
    rw [I,pow_one,two_is_uniformizer]
  let := finite_cyclic 1
  exact Finite.of_injective (Ideal.quotEquivOfEq he.symm) (Ideal.quotEquivOfEq he.symm).injective

theorem finite_ambient (n : ℕ) : Finite (Big (2 : ℤ_[2]) n) := by
  let := finite_cyclic n
  let := finite_cyclic (n+n)
  unfold Big
  infer_instance

theorem dyadic_counterexample :
    IsDiscreteValuationRing ℤ_[2] ∧
    Ideal.span ({(2 : ℤ_[2])} : Set ℤ_[2]) = IsLocalRing.maximalIdeal ℤ_[2] ∧
    Finite (ℤ_[2] ⧸ IsLocalRing.maximalIdeal ℤ_[2]) ∧
    ∀ n : ℕ, 2 ≤ n → Finite (Big (2 : ℤ_[2]) n) ∧
      ∃ N₀ : Submodule ℤ_[2] (Big (2 : ℤ_[2]) n),
        Nonempty (Q (2 : ℤ_[2]) n ≃ₗ[ℤ_[2]] N₀) ∧
        Nonempty ((Big (2 : ℤ_[2]) n ⧸ N₀) ≃ₗ[ℤ_[2]]
          (Q (2 : ℤ_[2]) n × Q (2 : ℤ_[2]) n)) ∧
        ¬ ∃ L : Submodule ℤ_[2] (Big (2 : ℤ_[2]) n),
          Nonempty (L ≃ₗ[ℤ_[2]] Small (2 : ℤ_[2])) ∧
          Nonempty (↥(N₀.comap L.subtype) ≃ₗ[ℤ_[2]] Q (2 : ℤ_[2]) 1) ∧
          Nonempty ((↥L ⧸ N₀.comap L.subtype) ≃ₗ[ℤ_[2]]
            (Q (2 : ℤ_[2]) 1 × Q (2 : ℤ_[2]) 1)) :=
  ⟨inferInstance,two_is_uniformizer,finite_residue,fun n hn =>
    ⟨finite_ambient n,stanley_negative n hn⟩⟩

end EmbeddedSaturation
namespace EmbeddedSaturation

noncomputable section

abbrev D := ℤ_[2]
abbrev layer (a : ℕ) := D ⧸ (IsLocalRing.maximalIdeal D ^ a)

def toLayer (a : ℕ) : Q (2 : D) a ≃ₗ[D] layer a := by
  unfold layer D
  rw [← two_is_uniformizer]

abbrev shape (t : List ℕ) := (i : Fin t.length) → layer (t.get i)

def pair (a b : ℕ) : shape [a,b] ≃ₗ[D] (Q (2 : D) a × Q (2 : D) b) :=
  (LinearEquiv.piFinTwo D (fun i : Fin 2 => layer ([a,b].get i))).trans
    ((toLayer a).symm.prodCongr (toLayer b).symm)

def single (a : ℕ) : shape [a] ≃ₗ[D] Q (2 : D) a :=
  (LinearEquiv.piUnique D (fun i : Fin 1 => layer ([a].get i))).trans (toLayer a).symm

theorem no_saturation : ¬ wishpool_target_prop := by
  intro h
  let p : D := 2
  let _ : Finite (IsLocalRing.ResidueField D) := finite_residue
  let := finite_ambient 2
  obtain ⟨N₀,⟨hu⟩,⟨hv⟩,hbad⟩ := stanley_negative 2 (by decide)
  have part1 : StanleyPartition [2,1] := by simp [StanleyPartition]
  have part2 : StanleyPartition [1] := by simp [StanleyPartition]
  have part3 : StanleyPartition [1,1] := by simp [StanleyPartition]
  obtain ⟨L,⟨eL⟩,⟨eN⟩,⟨eQ⟩⟩ :=
    h D (Big p 2) [2,1] [1] [1,1] part1 part2 part3 2 (by decide) N₀
      ⟨(pair 4 2).symm⟩ ⟨hu.symm.trans (single 2).symm⟩ ⟨hv.trans (pair 2 2).symm⟩
  exact hbad ⟨L,⟨eL.trans (pair 2 1)⟩,⟨eN.trans (single 1)⟩,⟨eQ.trans (pair 1 1)⟩⟩

end
end EmbeddedSaturation
