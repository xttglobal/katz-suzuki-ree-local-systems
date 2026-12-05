/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePowerCoverGroups
import SuzukiGrossMonodromyKummerSubgroup

/-!
# The pointed power-cover subgroup from the connected regular cover theorem

`Katz.PointedPowerCoverSubgroup` is the Kummer instance of
`Suzuki.GrossMonodromy.ConnectedRegularCoverSubgroup`. Over an algebraically closed field `k`
and for `m > 0` invertible in `k`, the power map `T ↦ T ^ m` of `G_m = Spec k[T, T⁻¹]`
(composed with the given chart `c⁻¹ : G_m ≅ U`) is a connected finite étale cover of `U`
(finite and étale by `Ladic.laurentPowerSchemeMap_finite` / `_etale` in
`Ladic/LaurentKummerPowerCoverGeometry.lean`, through the Kummer root cover of
`Ladic/KummerRootCover.lean`). The group `μ_m(k)` acts on it over `U` by `T ↦ ζ T`, and the
action is simply transitive on every geometric fibre: the fibre over a geometric point is the set
of `m`-th roots of one element of `Ω^×`, and every `m`-th root of unity of `Ω` comes from `k`.
The deck homomorphism is the torsor monodromy of this action.
-/

noncomputable section
namespace Katz.FullFundamental
open CategoryTheory AlgebraicGeometry Ladic Polynomial
set_option autoImplicit false

section Ring
variable {k : Type} [Field k]

theorem laurentRingHom_ext {B : Type} [CommRing B] (f g : LaurentPolynomial k →+* B)
    (hc : ∀ a : k, f (LaurentPolynomial.C a) = g (LaurentPolynomial.C a))
    (ht : f (LaurentPolynomial.T 1) = g (LaurentPolynomial.T 1)) : f = g := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (X : k[X]))
  apply Polynomial.ringHom_ext
  · simpa only [RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent,
      Polynomial.toLaurent_C] using hc
  · simpa only [RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent,
      Polynomial.toLaurent_X] using ht

/-- The rescaling `T ↦ ζ T` of the Laurent coordinate. -/
def rootScale (ζ : kˣ) : LaurentPolynomial k →+* LaurentPolynomial k :=
  LaurentPolynomial.eval₂ LaurentPolynomial.C
    (Units.map (LaurentPolynomial.C : k →+* LaurentPolynomial k).toMonoidHom ζ *
      laurentPowerVariableUnit k)

theorem rootScale_C (ζ : kˣ) (a : k) :
    rootScale ζ (LaurentPolynomial.C a) = LaurentPolynomial.C a :=
  LaurentPolynomial.eval₂_C _ _ _

theorem rootScale_T (ζ : kˣ) :
    rootScale ζ (LaurentPolynomial.T 1) =
      LaurentPolynomial.C (ζ : k) * LaurentPolynomial.T 1 := by
  change LaurentPolynomial.eval₂ _ _ (LaurentPolynomial.T ((1 : ℕ) : ℤ)) = _
  rw [LaurentPolynomial.eval₂_T_n, pow_one]
  rfl

theorem rootScale_comp (ζ η : kˣ) : (rootScale ζ).comp (rootScale η) = rootScale (ζ * η) := by
  apply laurentRingHom_ext
  · intro a
    rw [RingHom.comp_apply, rootScale_C, rootScale_C, rootScale_C]
  · rw [RingHom.comp_apply, rootScale_T, map_mul, rootScale_C, rootScale_T, rootScale_T,
      Units.val_mul, map_mul]
    ring

theorem rootScale_one : rootScale (1 : kˣ) = RingHom.id (LaurentPolynomial k) := by
  apply laurentRingHom_ext
  · intro a
    rw [rootScale_C, RingHom.id_apply]
  · rw [rootScale_T, Units.val_one, map_one, one_mul, RingHom.id_apply]

theorem laurentPowerRingHom_C (m : ℕ) (a : k) :
    laurentPowerRingHom k m (LaurentPolynomial.C a) = LaurentPolynomial.C a :=
  LaurentPolynomial.eval₂_C _ _ _

theorem rootScale_power {m : ℕ} (ζ : kˣ) (hζ : ζ ^ m = 1) :
    (rootScale ζ).comp (laurentPowerRingHom k m) = laurentPowerRingHom k m := by
  apply laurentRingHom_ext
  · intro a
    rw [RingHom.comp_apply, laurentPowerRingHom_C, rootScale_C]
  · rw [RingHom.comp_apply, laurentPowerRingHom_variable, map_pow, rootScale_T, mul_pow,
      ← map_pow, ← Units.val_pow_eq_pow_val, hζ, Units.val_one, map_one, one_mul]

theorem laurent_natCast_isUnit {m : ℕ} (hmk : (m : k) ≠ 0) :
    IsUnit (m : LaurentPolynomial k) := by
  rw [← map_natCast (LaurentPolynomial.C : k →+* LaurentPolynomial k)]
  exact (isUnit_iff_ne_zero.mpr hmk).map _

/-- Every `m`-th root of unity of `Ω` is the image of one of `k`, for `k` algebraically closed. -/
theorem exists_rootOfUnity_preimage [IsAlgClosed k] {Ω : Type} [Field Ω] (ι : k →+* Ω)
    {m : ℕ} (hm : 0 < m) (r : Ω) (hr : r ^ m = 1) : ∃ ζ : k, ζ ^ m = 1 ∧ ι ζ = r := by
  let p : k[X] := X ^ m - C 1
  have hpm : p.Monic := monic_X_pow_sub_C 1 hm.ne'
  have hp0 : p.map ι ≠ 0 := (hpm.map ι).ne_zero
  have hroot : r ∈ (p.map ι).roots := by
    rw [mem_roots hp0]
    simp [p, hr]
  rw [← roots_map_of_injective_of_card_eq_natDegree ι.injective
    IsAlgClosed.card_roots_eq_natDegree] at hroot
  obtain ⟨ζ, hζ, rfl⟩ := Multiset.mem_map.mp hroot
  refine ⟨ζ, ?_, rfl⟩
  have := (mem_roots hpm.ne_zero).mp hζ
  simpa [p, sub_eq_zero] using this

end Ring

theorem specMap_ofHom_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (f : S →+* T) (g : R →+* S) :
    Spec.map (CommRingCat.ofHom f) ≫ Spec.map (CommRingCat.ofHom g) =
      Spec.map (CommRingCat.ofHom (f.comp g)) := by
  rw [← Spec.map_comp]
  rfl

section Cover
variable {k : Type} [Field k] {U : Scheme.{0}} (c : U ≅ Spec (.of (LaurentPolynomial k)))
  (m : ℕ) (hm : 0 < m) (hmk : (m : k) ≠ 0)

/-- The power cover `T ↦ T ^ m`, followed by the chart, as a finite étale cover of `U`. -/
def powerCover : FiniteEtaleOver U :=
  letI := laurentPowerSchemeMap_finite k m hm
  letI := laurentPowerSchemeMap_etale k m hm (laurent_natCast_isUnit hmk)
  MorphismProperty.Over.mk ⊤ (laurentPowerSchemeMap k m ≫ c.inv) ⟨inferInstance, inferInstance⟩

theorem rootScale_over (ζ : rootsOfUnity m k) :
    Spec.map (CommRingCat.ofHom (rootScale (ζ : kˣ))) ≫ (laurentPowerSchemeMap k m ≫ c.inv) =
      laurentPowerSchemeMap k m ≫ c.inv := by
  rw [← Category.assoc]
  congr 1
  change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (laurentPowerRingHom k m)) = _
  rw [specMap_ofHom_comp, rootScale_power _ ((mem_rootsOfUnity m _).mp ζ.prop)]
  rfl

/-- The deck transformation `T ↦ ζ T` of the power cover. -/
def rootScaleHom (ζ : rootsOfUnity m k) : powerCover c m hm hmk ⟶ powerCover c m hm hmk :=
  MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom (rootScale (ζ : kˣ))))
    (rootScale_over c m ζ)

theorem rootScaleHom_left (ζ : rootsOfUnity m k) :
    (rootScaleHom c m hm hmk ζ).left = Spec.map (CommRingCat.ofHom (rootScale (ζ : kˣ))) := rfl

theorem rootScaleHom_comp (ζ η : rootsOfUnity m k) :
    rootScaleHom c m hm hmk ζ ≫ rootScaleHom c m hm hmk η = rootScaleHom c m hm hmk (ζ * η) := by
  apply MorphismProperty.Over.Hom.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [specMap_ofHom_comp, rootScale_comp]

theorem rootScaleHom_one : rootScaleHom c m hm hmk 1 = 𝟙 _ := by
  apply MorphismProperty.Over.Hom.ext
  change Spec.map (CommRingCat.ofHom (rootScale ((1 : rootsOfUnity m k) : kˣ))) = 𝟙 _
  rw [OneMemClass.coe_one, rootScale_one]
  exact Spec.map_id _

/-- The deck automorphism `T ↦ ζ T`. -/
def rootScaleIso (ζ : rootsOfUnity m k) : powerCover c m hm hmk ≅ powerCover c m hm hmk where
  hom := rootScaleHom c m hm hmk ζ
  inv := rootScaleHom c m hm hmk ζ⁻¹
  hom_inv_id := by rw [rootScaleHom_comp, mul_inv_cancel, rootScaleHom_one]
  inv_hom_id := by rw [rootScaleHom_comp, inv_mul_cancel, rootScaleHom_one]

/-- The action of `μ_m(k)` on the power cover. -/
def powerCoverAction : rootsOfUnity m k →* Aut (powerCover c m hm hmk) where
  toFun := rootScaleIso c m hm hmk
  map_one' := Iso.ext (rootScaleHom_one c m hm hmk)
  map_mul' ζ η := by
    apply Iso.ext
    rw [Aut.Aut_mul_def, Iso.trans_hom]
    change rootScaleHom c m hm hmk (ζ * η) = rootScaleHom c m hm hmk η ≫ rootScaleHom c m hm hmk ζ
    rw [rootScaleHom_comp, mul_comm]

/-- The action is simply transitive on the geometric fibre through any point. -/
theorem powerCover_regular [IsAlgClosed k] {Ω : Type} [Field Ω]
    (x : Spec (.of Ω) ⟶ Spec (.of (LaurentPolynomial k))) (y : Spec (.of Ω) ⟶ U)
    (hx : x ≫ (laurentPowerSchemeMap k m ≫ c.inv) = y) :
    Function.Bijective (fun ζ : rootsOfUnity m k =>
      (finiteEtaleGeometricFiber y).map (powerCoverAction c m hm hmk ζ).hom
        (⟨x, hx⟩ : (finiteEtaleGeometricFiber y).obj (powerCover c m hm hmk))) := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective x
  have hT : φ.hom (LaurentPolynomial.T 1) ≠ 0 :=
    ((laurentPowerVariableUnit k).isUnit.map φ.hom).ne_zero
  constructor
  · intro ζ η h
    have h1 : Spec.map φ ≫ Spec.map (CommRingCat.ofHom (rootScale (ζ : kˣ))) =
        Spec.map φ ≫ Spec.map (CommRingCat.ofHom (rootScale (η : kˣ))) :=
      congrArg Subtype.val h
    rw [← Spec.map_comp, ← Spec.map_comp] at h1
    have h2 := congrArg (fun g => g.hom (LaurentPolynomial.T 1)) (Spec.map_injective h1)
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, rootScale_T,
      map_mul] at h2
    have h3 : (φ.hom.comp LaurentPolynomial.C) ((ζ : kˣ) : k) =
        (φ.hom.comp LaurentPolynomial.C) ((η : kˣ) : k) :=
      mul_right_cancel₀ hT h2
    exact Subtype.ext (Units.ext ((φ.hom.comp LaurentPolynomial.C).injective h3))
  · rintro ⟨q, hq⟩
    obtain ⟨ψ, rfl⟩ := Spec.map_surjective q
    have hP : Spec.map ψ ≫ laurentPowerSchemeMap k m = Spec.map φ ≫ laurentPowerSchemeMap k m := by
      change Spec.map ψ ≫ (laurentPowerSchemeMap k m ≫ c.inv) = y at hq
      have h := hq.trans hx.symm
      simp only [← Category.assoc, cancel_mono] at h
      exact h
    have hring : CommRingCat.ofHom (laurentPowerRingHom k m) ≫ ψ =
        CommRingCat.ofHom (laurentPowerRingHom k m) ≫ φ := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_comp]
      exact hP
    have hval (a : LaurentPolynomial k) :
        ψ.hom (laurentPowerRingHom k m a) = φ.hom (laurentPowerRingHom k m a) := by
      have h := congrArg (fun g => g.hom a) hring
      simpa only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] using h
    have hC (a : k) : ψ.hom (LaurentPolynomial.C a) = φ.hom (LaurentPolynomial.C a) := by
      have h := hval (LaurentPolynomial.C a)
      rwa [laurentPowerRingHom_C] at h
    have hTm : ψ.hom (LaurentPolynomial.T 1) ^ m = φ.hom (LaurentPolynomial.T 1) ^ m := by
      have h := hval (LaurentPolynomial.T 1)
      rwa [laurentPowerRingHom_variable, map_pow, map_pow] at h
    set r := ψ.hom (LaurentPolynomial.T 1) * (φ.hom (LaurentPolynomial.T 1))⁻¹ with hr
    have hrm : r ^ m = 1 := by
      rw [hr, mul_pow, inv_pow, hTm, mul_inv_cancel₀ (pow_ne_zero _ hT)]
    obtain ⟨ζ, hζm, hζr⟩ := exists_rootOfUnity_preimage (φ.hom.comp LaurentPolynomial.C) hm r hrm
    letI : NeZero m := ⟨hm.ne'⟩
    refine ⟨rootsOfUnity.mkOfPowEq ζ hζm, Subtype.ext ?_⟩
    change Spec.map φ ≫ Spec.map (CommRingCat.ofHom
      (rootScale ((rootsOfUnity.mkOfPowEq ζ hζm : rootsOfUnity m k) : kˣ))) = Spec.map ψ
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply laurentRingHom_ext
    · intro a
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, rootScale_C]
      exact (hC a).symm
    · simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, rootScale_T,
        map_mul, rootsOfUnity.coe_mkOfPowEq]
      change (φ.hom.comp LaurentPolynomial.C) ζ * _ = _
      rw [hζr, hr, inv_mul_cancel_right₀ hT]

end Cover

/-- `Katz.PointedPowerCoverSubgroup` follows from
`Suzuki.GrossMonodromy.ConnectedRegularCoverSubgroup`: the deck homomorphism is the torsor
monodromy of the `μ_m(k)`-action `T ↦ ζ T` on the power cover. -/
theorem pointedPowerCoverSubgroup_of_connectedRegular
    (regular : Suzuki.GrossMonodromy.ConnectedRegularCoverSubgroup) :
    PointedPowerCoverSubgroup := by
  intro k Ω _ _ _ _ U c m hm hmk x y hx
  letI : ConnectedSpace (powerCover c m hm hmk).left := by
    change ConnectedSpace (PrimeSpectrum (LaurentPolynomial k))
    infer_instance
  have reg := powerCover_regular c m hm hmk x y hx
  haveI : NeZero m := ⟨hm.ne'⟩
  obtain ⟨inj, range⟩ :=
    regular y (powerCover c m hm hmk) (powerCoverAction c m hm hmk) ⟨x, hx⟩ reg
  exact ⟨_, inj, range⟩

end Katz.FullFundamental

#print axioms Katz.FullFundamental.pointedPowerCoverSubgroup_of_connectedRegular
