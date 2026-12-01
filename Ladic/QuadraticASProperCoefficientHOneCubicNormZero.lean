/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.QuadraticASEllipticCubicNormZero
import Ladic.QuadraticASProperDegreeZeroEllipticComparison
import Ladic.ClassGroupPicardRingEquivNaturality
import Ladic.NativeAffineRingPicardPullbackNaturality

/-! The horizontal-chord norm relation transports through affine Picard
naturality, the full infinity kernel, and native Kummer comparison to
the same proper Gaussian coefficient H¹. -/
noncomputable section
namespace Ladic.GaussianProper
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {K : Type} [Field K] [CharP K 3] [IsAlgClosed K]

private theorem affinePicard_ringEquiv (g : AffineAlgebra K ≃+* AffineAlgebra K)
    (x : Additive (ClassGroup (AffineAlgebra K))) :
    affinePicardEquiv ((ClassGroup.mulEquiv g).toAdditive x) =
      nativeGeometricPicardPullbackHom (Spec.map (CommRingCat.ofHom g.toRingHom))
        (affinePicardEquiv x) := by
  let A := AffineAlgebra K
  change nativeAffineRingPicardEquiv A
      (Additive.ofMul (ClassGroup.equivPic A (ClassGroup.mulEquiv g x.toMul))) =
    nativeGeometricPicardPullbackHom (Spec.map (CommRingCat.ofHom g.toRingHom))
      (nativeAffineRingPicardEquiv A (Additive.ofMul (ClassGroup.equivPic A x.toMul)))
  exact (congrArg (fun p : CommRing.Pic A => nativeAffineRingPicardEquiv A (Additive.ofMul p))
    (classGroupEquivPic_ringEquiv_naturality g x.toMul)).trans
      (nativeAffineRingPicardEquiv_pullback g.toRingHom
        (Additive.ofMul (ClassGroup.equivPic A x.toMul)))

theorem picardRestriction_cubic (d : Multiplicative (ZMod 3))
    (x : NativeGeometricPicard (curve (K := K))) :
    picardRestriction (nativeGeometricPicardPullback (cubicDeck d) x) =
      (ClassGroup.mulEquiv (affineCubicDeckRing d).toRingEquiv).toAdditive
        (picardRestriction x) := by
  apply (affinePicardEquiv (K := K)).injective
  calc
    _ = nativeGeometricPicardPullback affineInclusion
        (nativeGeometricPicardPullback (cubicDeck d) x) :=
      picardRestriction_affine_coordinate _
    _ = nativeGeometricPicardPullback (affineInclusion ≫ cubicDeck d) x :=
      (nativeGeometricPicardPullback_comp affineInclusion (cubicDeck d) x).symm
    _ = nativeGeometricPicardPullback (affineCubicDeck d ≫ affineInclusion) x :=
      congrArg (fun f => nativeGeometricPicardPullback f x) (affineInclusion_cubicDeck d)
    _ = nativeGeometricPicardPullback (affineCubicDeck d)
        (nativeGeometricPicardPullback affineInclusion x) :=
      nativeGeometricPicardPullback_comp (affineCubicDeck d) affineInclusion x
    _ = nativeGeometricPicardPullback (affineCubicDeck d)
        (affinePicardEquiv (picardRestriction x)) :=
      congrArg (nativeGeometricPicardPullback (affineCubicDeck d))
        (picardRestriction_affine_coordinate x).symm
    _ = _ := (affinePicard_ringEquiv (affineCubicDeckRing d).toRingEquiv
      (picardRestriction x)).symm

theorem nativePicard_cubic_torsion_norm_zero (d : Multiplicative (ZMod 3)) (hd : d ≠ 1)
    (n : ℕ) (hn : 0 < n) (x : NativeGeometricPicard (curve (K := K)))
    (hx : n • x = 0) :
    x + nativeGeometricPicardPullback (cubicDeck d) x +
      nativeGeometricPicardPullback (cubicDeck d⁻¹) x = 0 := by
  let y := x + nativeGeometricPicardPullback (cubicDeck d) x +
    nativeGeometricPicardPullback (cubicDeck d⁻¹) x
  have hy : n • y = 0 := by
    change n • (x + nativeGeometricPicardPullbackHom (cubicDeck d) x +
      nativeGeometricPicardPullbackHom (cubicDeck d⁻¹) x) = 0
    rw [nsmul_add, nsmul_add, ← map_nsmul, ← map_nsmul, hx,
      map_zero, map_zero, zero_add, zero_add]
  have hr : picardRestriction y = 0 := by
    change picardRestriction (x + nativeGeometricPicardPullback (cubicDeck d) x +
      nativeGeometricPicardPullback (cubicDeck d⁻¹) x) = 0
    rw [map_add, map_add, picardRestriction_cubic, picardRestriction_cubic]
    exact affineClass_cubic_norm_zero d hd (picardRestriction x)
  have hz : (⟨y, normDegree_torsion_zero n hn y hy⟩ : degreeZeroPicard (K := K)) = 0 :=
    degreeZeroRestriction_injective (by
      change picardRestriction y = picardRestriction 0
      exact hr.trans (map_zero _).symm)
  exact congrArg Subtype.val hz

variable (ℓ : ℕ) [Fact ℓ.Prime] (hunit : IsUnit (ℓ : K))

private theorem separatedExt {W X Y : Scheme} [Y.IsSeparated]
    (j : W ⟶ X) (hj : j.ker = ⊥) (f g : X ⟶ Y) (h : j ≫ f = j ≫ g) : f = g := by
  have hk : (equalizer.ι f g).ker = ⊥ := by
    apply le_antisymm ?_ bot_le
    have hl := (equalizer.lift j h).le_ker_comp (equalizer.ι f g)
    simpa only [equalizer.lift_ι, hj] using hl
  letI : IsIso (equalizer.ι f g) := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr hk
  rw [← cancel_epi (equalizer.ι f g)]
  exact equalizer.condition f g

private theorem specKerZero {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Injective f) :
    (Spec.map (CommRingCat.ofHom f)).ker = ⊥ := by
  have hi : Function.Injective (Spec.map (CommRingCat.ofHom f)).appTop.hom := by
    intro x y he
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of A)).hom).1
    apply hf
    have hn := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f)
    have hx := ConcreteCategory.congr_hom hn x
    have hy := ConcreteCategory.congr_hom hn y
    exact hx.symm.trans ((congrArg (Scheme.ΓSpecIso (.of B)).hom he).trans hy)
  exact Scheme.IdealSheafData.ext_of_isAffine (by
    simpa only [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply,
      Scheme.Hom.appTop] using
      (RingHom.injective_iff_ker_eq_bot _).mp hi)

private theorem infinityDense : (toInfinity (K := K)).ker = ⊥ := by
  apply specKerZero
  have ht : algebraMap K[X] (InfinityAlgebra K) X ∈ nonZeroDivisors (InfinityAlgebra K) := by
    apply mem_nonZeroDivisors_iff_left.mpr
    intro z hz
    rw [← Algebra.smul_def] at hz
    exact (smul_eq_zero_iff_right (X_ne_zero : (X : K[X]) ≠ 0)).mp hz
  apply IsLocalization.injective (S := OverlapAlgebra K)
    (M := Submonoid.powers (algebraMap K[X] (InfinityAlgebra K) X))
  rintro x ⟨n, rfl⟩
  exact pow_mem ht n

private theorem pushoutExt {W A B Y : Scheme}
    (a : W ⟶ A) (b : W ⟶ B) [HasPushout a b] [Y.IsSeparated] (hb : b.ker = ⊥)
    (f g : pushout a b ⟶ Y) (h : pushout.inl a b ≫ f = pushout.inl a b ≫ g) : f = g := by
  apply pushout.hom_ext h
  apply separatedExt b hb
  calc
    _ = (a ≫ pushout.inl a b) ≫ f := by rw [← Category.assoc, ← pushout.condition]
    _ = a ≫ (pushout.inl a b ≫ f) := Category.assoc _ _ _
    _ = a ≫ (pushout.inl a b ≫ g) := congrArg (fun z => a ≫ z) h
    _ = _ := by rw [← Category.assoc, pushout.condition, Category.assoc]

private theorem curveAffineExt {Y : Scheme} [Y.IsSeparated]
    (f g : curve (K := K) ⟶ Y)
    (h : affineInclusion ≫ f = affineInclusion ≫ g) : f = g :=
  pushoutExt toAffine toInfinity infinityDense f g h

theorem cubicDeck_structureMap (d : Multiplicative (ZMod 3)) :
    cubicDeck (K := K) d ≫ structureMap = structureMap := by
  have hs : affineInclusion (K := K) ≫ structureMap =
      Spec.map (CommRingCat.ofHom (algebraMap K (AffineAlgebra K))) := by
    unfold structureMap
    rw [← Category.assoc, affineInclusion_projection, Category.assoc,
      Ree.InfinityChart.RationalBase.affine_structure]
    change Spec.map (CommRingCat.ofHom (algebraMap K[X] (AffineAlgebra K))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K K[X])) = _
    rw [← Spec.map_comp]
    rfl
  apply curveAffineExt
  rw [← Category.assoc, affineInclusion_cubicDeck, Category.assoc, hs]
  change Spec.map (CommRingCat.ofHom (affineCubicDeckRing d).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap K (AffineAlgebra K))) = _
  rw [← Spec.map_comp]
  have he : (affineCubicDeckRing (K := K) d).toRingHom.comp
      (algebraMap K (AffineAlgebra K)) = algebraMap K (AffineAlgebra K) :=
    RingHom.ext (fun c => (affineCubicDeckRing d).commutes c)
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) he

include hunit in
private theorem nativeIntegralHOne_ext (x y : (curve (K := K)).EllAdicCohomology ℓ 1)
    (h : ∀ r, Sheaf.H.map ((ellAdicConstantCone (curve (K := K)) ℓ).π.app
      (Opposite.op r)) 1 x = Sheaf.H.map
        ((ellAdicConstantCone (curve (K := K)) ℓ).π.app (Opposite.op r)) 1 y) : x = y := by
  apply (coefficientHOnePicardTateLinearEquiv ℓ hunit).injective
  apply Subtype.ext
  funext r
  rw [coefficientHOnePicardTateLinearEquiv_coordinate,
    coefficientHOnePicardTateLinearEquiv_coordinate, h r]

include hunit in
theorem coefficientHOne_cubic_norm_zero (d : Multiplicative (ZMod 3)) (hd : d ≠ 1)
    (x : (curve (K := K)).EllAdicCohomology ℓ 1) :
    x + ellAdicCohomologyPullback (cubicDeck d) ℓ 1 x +
      ellAdicCohomologyPullback (cubicDeck d⁻¹) ℓ 1 x = 0 := by
  apply nativeIntegralHOne_ext ℓ hunit
  intro r
  rw [map_add, map_add, map_zero, ellAdicCohomologyPullback_reduction,
    ellAdicCohomologyPullback_reduction]
  apply (compatibleKummerPicardTorsionEquiv ℓ hunit r).injective
  apply Subtype.ext
  rw [map_add, map_add, map_zero]
  simp only [AddSubgroup.coe_add, AddSubgroup.coe_zero]
  rw [
    compatibleKummerPicardTorsionEquiv_pullback ℓ hunit _ (cubicDeck_structureMap d),
    compatibleKummerPicardTorsionEquiv_pullback ℓ hunit _ (cubicDeck_structureMap d⁻¹)]
  exact nativePicard_cubic_torsion_norm_zero d hd (ℓ ^ r)
    (pow_pos (Fact.out : ℓ.Prime).pos r) _
    (compatibleKummerPicardTorsionEquiv ℓ hunit r
      (Sheaf.H.map ((ellAdicConstantCone (curve (K := K)) ℓ).π.app
        (Opposite.op r)) 1 x)).property

end Ladic.GaussianProper
