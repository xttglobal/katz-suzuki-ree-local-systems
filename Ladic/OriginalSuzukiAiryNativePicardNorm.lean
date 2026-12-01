/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.OriginalSuzukiAiryInfinityNormalizationFibre
import Ladic.OriginalSuzukiAiryReciprocalBaseNativePicard
import Ladic.NativeSchemeOpenChartUnitNormSections
import Ladic.NativeFiniteChartLineBaseOpenFrames
import Ladic.NativeGeometricLineFrameClass
import Ladic.NativeContinuousTorsorDirectImage
import Ladic.NativeSheafHOneTorsorClassComparison
import Ladic.NativeGeometricLineFrameTensorPairing
import Ladic.NativeSheafHOnePairingClass
import Ladic.ActualSpecAffineUnitSheafNormDiagram
import Ladic.NativeSchemeChartUnitNormRefinement
import Ladic.NativeBinaryOpenSheafHomGluing
import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.LinearAlgebra.FreeModule.PID

/-! The same original normal proper rank-four Airy cover has a Picard
norm to its reciprocal base. The inverse normalization is finite free by
its inclusion in its own canonical fraction field; both chart
determinant norms agree through the original Laurent cover. All local
frames and the full norm diagram are proved. -/
noncomputable section
namespace Suzuki.OriginalAiryNativeNorm
open Ladic Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open scoped LaurentPolynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] nativeLineOverWeakSheafify nativeLineOverLocallyBijective
local instance airyNormHasExt (X : Scheme.{0}) :
    HasExt.{0} (Sheaf (Opens.grothendieckTopology X) Ab.{0}) :=
  IsGrothendieckAbelian.hasExt _
variable {K : Type} [Field K] [CharP K 2]

instance inverseNormalization_free (n : ℕ) (a : K) :
    Module.Free K[X] (OriginalAiryIntrinsicInverseNormalization n a) := by
  let A : Type := OriginalAiryInverseMonicAlgebra n a
  let N : Type := OriginalAiryIntrinsicInverseNormalization n a
  letI : Module.Free K[X] A := (originalAiryInverseMonicAlgebra_free_rank n a).1
  letI : Module.IsTorsionFree K[X] (FractionRing A) := inferInstance
  let ι : N →ₗ[K[X]] FractionRing A :=
    (integralClosure K[X] (FractionRing A)).val.toLinearMap
  letI : Module.IsTorsionFree K[X] N := Function.Injective.moduleIsTorsionFree ι
    Subtype.val_injective (fun r z => ι.map_smul r z)
  exact Module.free_of_finite_type_torsion_free'

theorem line_frameBaseNeighborhood (n : ℕ) (a : K) (L : NativeGeometricLine (originalAiryNormalGlobalScheme n a))
    (y : OriginalAiryReciprocalBase.base (K := K)) :
    ∃ W : (OriginalAiryReciprocalBase.base (K := K)).Opens, y ∈ W ∧
      Nonempty ((moduleLineFrameSheaf (originalAiryNormalGlobalScheme n a).sheaf L.val).obj.obj
        (op (originalAiryNormalGlobalCoverMap n a ⁻¹ᵁ W))) := by
  rcases OriginalAiryReciprocalBase.covered y with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · obtain ⟨a, ha, ht⟩ := nativeFiniteChartLine_baseOpenFrameSection
      (K[X]) (OriginalAiryIntrinsicInverseNormalization n a) (originalAiryNormalGlobalCoverMap n a) OriginalAiryReciprocalBase.affine (originalAiryNormalInverseToGlobal n a)
      (originalAiryNormalGlobalCover_inverse_cartesian n a).flip L x.asIdeal
    exact ⟨OriginalAiryReciprocalBase.affine ''ᵁ PrimeSpectrum.basicOpen a, ⟨x, ha, rfl⟩, ht⟩
  · obtain ⟨a, ha, ht⟩ := nativeFiniteChartLine_baseOpenFrameSection
      (K[X]) (OriginalAiryAffineAlgebra n a) (originalAiryNormalGlobalCoverMap n a) OriginalAiryReciprocalBase.infinity (originalAiryNormalAffineToGlobal n a)
      (originalAiryNormalGlobalCover_affine_cartesian n a).flip L x.asIdeal
    exact ⟨OriginalAiryReciprocalBase.infinity ''ᵁ PrimeSpectrum.basicOpen a, ⟨x, ha, rfl⟩, ht⟩

theorem directImageFrame_locallyNonempty (n : ℕ) (a : K) (L : NativeGeometricLine (originalAiryNormalGlobalScheme n a))
    (U : (OriginalAiryReciprocalBase.base (K := K)).Opens) :
    sheafSectionsSieve ((TopCat.Sheaf.pushforward (Type) (originalAiryNormalGlobalCoverMap n a).base).obj
      (moduleLineFrameSheaf (originalAiryNormalGlobalScheme n a).sheaf L.val)) U ∈
        Opens.grothendieckTopology (OriginalAiryReciprocalBase.base (K := K)) U := by
  intro y hy
  obtain ⟨W, hyW, ⟨t⟩⟩ := line_frameBaseNeighborhood n a L y
  let V := U ⊓ W
  let F := moduleLineFrameSheaf (originalAiryNormalGlobalScheme n a).sheaf L.val
  refine ⟨V, homOfLE inf_le_left, ?_, ⟨hy, hyW⟩⟩
  exact ⟨F.obj.map (homOfLE ((originalAiryNormalGlobalCoverMap n a).preimage_mono
    (show V ≤ W from inf_le_right))).op t⟩

def directImageFrameTorsor (n : ℕ) (a : K) (L : NativeGeometricLine (originalAiryNormalGlobalScheme n a)) :
    AbelianSheafTorsor (nativeSchemeUnitPushforward (originalAiryNormalGlobalCoverMap n a)) :=
  nativeContinuousTorsorDirectImage (originalAiryNormalGlobalCoverMap n a).base
    (ringUnitsSheaf (originalAiryNormalGlobalScheme n a).sheaf) (nativeGeometricLineFrameTorsor (originalAiryNormalGlobalScheme n a) L)
    (directImageFrame_locallyNonempty n a L)

def directImageLineClass (n : ℕ) (a : K) (L : NativeGeometricLine (originalAiryNormalGlobalScheme n a)) :
    Sheaf.H (nativeSchemeUnitPushforward (originalAiryNormalGlobalCoverMap n a)) 1 :=
  nativeSheafHOneTorsorClass (nativeSchemeUnitPushforward (originalAiryNormalGlobalCoverMap n a))
    (directImageFrameTorsor n a L)

def directImageFrameIsoHom (n : ℕ) (a : K) (L M : NativeGeometricLine (originalAiryNormalGlobalScheme n a)) (e : L.val ≅ M.val) :
    AbelianSheafTorsor.Hom (directImageFrameTorsor n a L) (directImageFrameTorsor n a M) where
  hom := (TopCat.Sheaf.pushforward (Type) (originalAiryNormalGlobalCoverMap n a).base).map
    (moduleLineFrameIsoMap (originalAiryNormalGlobalScheme n a).sheaf e)
  equivariant {_} z x := moduleLineFrameIsoMap_equivariant (originalAiryNormalGlobalScheme n a).sheaf e _ z.toMul x

def directImageFrameTensorPairing (n : ℕ) (a : K) (L M : NativeGeometricLine (originalAiryNormalGlobalScheme n a)) :
    AbelianSheafTorsor.Pairing (directImageFrameTorsor n a L) (directImageFrameTorsor n a M)
      (directImageFrameTorsor n a (nativeGeometricLineTensor (originalAiryNormalGlobalScheme n a) L M)) := by
  let b := nativeGeometricLineFrameTensorPairing (originalAiryNormalGlobalScheme n a) L M
  exact {
    app := fun {U} => b.app (U := (Opens.map (originalAiryNormalGlobalCoverMap n a).base).op.obj U)
    naturality := fun f x y => b.naturality ((Opens.map (originalAiryNormalGlobalCoverMap n a).base).op.map f) x y
    equivariant := fun a c x y => b.equivariant a c x y }

theorem directImageLineClass_tensor (n : ℕ) (a : K) (L M : NativeGeometricLine (originalAiryNormalGlobalScheme n a)) :
    directImageLineClass n a (nativeGeometricLineTensor (originalAiryNormalGlobalScheme n a) L M) =
      directImageLineClass n a L + directImageLineClass n a M :=
  nativeSheafHOneTorsorClass_pairing _ _ _ _ (directImageFrameTensorPairing n a L M)

def directImagePicardClass (n : ℕ) (a : K) : NativeGeometricPicard (originalAiryNormalGlobalScheme n a) →
    Sheaf.H (nativeSchemeUnitPushforward (originalAiryNormalGlobalCoverMap n a)) 1 :=
  Quotient.lift (directImageLineClass n a) (fun L M h => nativeSheafHOneTorsorClass_eq_of_equivariant
    (nativeSchemeUnitPushforward (originalAiryNormalGlobalCoverMap n a)) (directImageFrameIsoHom n a L M h.some))

def directImagePicardClassAddHom (n : ℕ) (a : K) : NativeGeometricPicard (originalAiryNormalGlobalScheme n a) →+
    Sheaf.H (nativeSchemeUnitPushforward (originalAiryNormalGlobalCoverMap n a)) 1 :=
  AddMonoidHom.mk' (directImagePicardClass n a) (by
    intro x y
    refine Quotient.inductionOn₂ x y (fun L M => ?_)
    exact directImageLineClass_tensor n a L M)

theorem positiveOverlap_base (n : ℕ) (a : K) :
    (originalAiryAffineOverlapHom n a).toRingHom.comp
        (algebraMap K[X] (OriginalAiryAffineAlgebra n a)) =
      (algebraMap (LaurentPolynomial K) (OriginalAiryLaurentAlgebra n a)).comp
        OriginalAiryReciprocalBase.laurentCoordinate := by
  apply RingHom.ext
  intro p
  exact (originalAiryAffineOverlapHom n a).commutes p

theorem positiveOverlap_localization (n : ℕ) (a : K) :
    IsLocalization.Away (algebraMap K[X] (OriginalAiryAffineAlgebra n a) X)
      (OriginalAiryLaurentAlgebra n a) := by
  letI := originalAiryAffineOverlap_pushout n a
  unfold IsLocalization.Away
  rw [← Algebra.algebraMapSubmonoid_powers]
  exact (Algebra.isLocalization_iff_isPushout (Submonoid.powers (X : K[X]))
    (LaurentPolynomial K)).mpr inferInstance

theorem inverseNorm_overlap (n : ℕ) (a : K) (z : OriginalAiryIntrinsicInverseNormalization n a) :
    Algebra.norm K[T;T⁻¹] (originalAiryNormalOverlapHom n a z) =
      OriginalAiryReciprocalBase.oppositeCoordinate (Algebra.norm K[X] z) := by
  letI := (OriginalAiryReciprocalBase.oppositeCoordinate (K := K)).toAlgebra
  letI : Module K[X] K[T;T⁻¹] := Algebra.toModule
  letI : Algebra (OriginalAiryIntrinsicInverseNormalization n a) (OriginalAiryLaurentAlgebra n a) :=
    (originalAiryNormalOverlapHom n a).toAlgebra
  letI : Algebra K[X] (OriginalAiryLaurentAlgebra n a) :=
    ((algebraMap K[T;T⁻¹] (OriginalAiryLaurentAlgebra n a)).comp OriginalAiryReciprocalBase.oppositeCoordinate).toAlgebra
  letI : Module K[X] (OriginalAiryLaurentAlgebra n a) := Algebra.toModule
  letI : SMul K[X] (OriginalAiryLaurentAlgebra n a) := Algebra.toSMul
  letI : SMul K[T;T⁻¹] (OriginalAiryLaurentAlgebra n a) := Algebra.toSMul
  letI : SMul (OriginalAiryIntrinsicInverseNormalization n a) (OriginalAiryLaurentAlgebra n a) := Algebra.toSMul
  letI : IsScalarTower K[X] K[T;T⁻¹] (OriginalAiryLaurentAlgebra n a) :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower K[X] (OriginalAiryIntrinsicInverseNormalization n a) (OriginalAiryLaurentAlgebra n a) :=
    IsScalarTower.of_algebraMap_eq' (originalAiryNormalOverlapHom_base n a).symm
  letI : IsLocalization.Away (X : K[X]) K[T;T⁻¹] := OriginalAiryReciprocalBase.oppositeCoordinate_localization
  letI : IsLocalization
      (Algebra.algebraMapSubmonoid (OriginalAiryIntrinsicInverseNormalization n a) (Submonoid.powers (X : K[X])))
      (OriginalAiryLaurentAlgebra n a) := by
    simpa only [Algebra.algebraMapSubmonoid_powers] using (originalAiryNormalOverlapLocalization n a)
  exact Algebra.norm_localization K[X] (Submonoid.powers (X : K[X])) z

theorem positiveNorm_overlap (n : ℕ) (a : K) (z : OriginalAiryAffineAlgebra n a) :
    Algebra.norm K[T;T⁻¹] (originalAiryAffineOverlapHom n a z) =
      OriginalAiryReciprocalBase.laurentCoordinate (Algebra.norm K[X] z) := by
  letI := (OriginalAiryReciprocalBase.laurentCoordinate (K := K)).toAlgebra
  letI : Module K[X] K[T;T⁻¹] := Algebra.toModule
  letI : Algebra K[X] (OriginalAiryLaurentAlgebra n a) :=
    ((algebraMap K[T;T⁻¹] (OriginalAiryLaurentAlgebra n a)).comp OriginalAiryReciprocalBase.laurentCoordinate).toAlgebra
  letI : Module K[X] (OriginalAiryLaurentAlgebra n a) := Algebra.toModule
  letI : SMul K[X] (OriginalAiryLaurentAlgebra n a) := Algebra.toSMul
  letI : SMul K[T;T⁻¹] (OriginalAiryLaurentAlgebra n a) := Algebra.toSMul
  letI : IsScalarTower K[X] K[T;T⁻¹] (OriginalAiryLaurentAlgebra n a) :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower K[X] (OriginalAiryAffineAlgebra n a) (OriginalAiryLaurentAlgebra n a) :=
    IsScalarTower.of_algebraMap_eq' (positiveOverlap_base n a).symm
  letI : IsLocalization.Away (X : K[X]) K[T;T⁻¹] := OriginalAiryReciprocalBase.laurentCoordinate_localization
  letI : IsLocalization
      (Algebra.algebraMapSubmonoid (OriginalAiryAffineAlgebra n a) (Submonoid.powers (X : K[X])))
      (OriginalAiryLaurentAlgebra n a) := by
    simpa only [Algebra.algebraMapSubmonoid_powers] using positiveOverlap_localization n a
  exact Algebra.norm_localization K[X] (Submonoid.powers (X : K[X])) z

def inverseUnitSheafNorm (n : ℕ) (a : K) := actualFiniteFreeAffineUnitSheafNorm K[X] (OriginalAiryIntrinsicInverseNormalization n a)
def positiveUnitSheafNorm (n : ℕ) (a : K) := actualFiniteFreeAffineUnitSheafNorm K[X] (OriginalAiryAffineAlgebra n a)

def overlapUnitSheafNorm (n : ℕ) (a : K) :=
  actualFiniteFreeAffineUnitSheafNorm K[T;T⁻¹] (OriginalAiryLaurentAlgebra n a)

theorem inverseUnitSheafNorm_overlap (n : ℕ) (a : K) :
    inverseUnitSheafNorm n a ≫
        nativeSchemeOpenChartUnitCoefficient OriginalAiryReciprocalBase.negative =
      nativeSchemeOpenChartUnitNormForward OriginalAiryReciprocalBase.negative
        (actualFiniteFreeAffineProjection K[X] (OriginalAiryIntrinsicInverseNormalization n a))
        (actualFiniteFreeAffineProjection K[T;T⁻¹] (OriginalAiryLaurentAlgebra n a))
        (originalAiryLaurentToNormalInverse n a)
        (actualSpecNormProjectionSquare OriginalAiryReciprocalBase.oppositeCoordinate (originalAiryNormalOverlapHom n a)
          (originalAiryNormalOverlapHom_base n a))
        (overlapUnitSheafNorm n a) :=
  actualSpecAffineUnitSheafNormDiagram OriginalAiryReciprocalBase.oppositeCoordinate (originalAiryNormalOverlapHom n a)
    (originalAiryNormalOverlapHom_base n a) (inverseNorm_overlap n a)

theorem positiveUnitSheafNorm_overlap (n : ℕ) (a : K) :
    positiveUnitSheafNorm n a ≫
        nativeSchemeOpenChartUnitCoefficient OriginalAiryReciprocalBase.positive =
      nativeSchemeOpenChartUnitNormForward OriginalAiryReciprocalBase.positive
        (actualFiniteFreeAffineProjection K[X] (OriginalAiryAffineAlgebra n a))
        (actualFiniteFreeAffineProjection K[T;T⁻¹] (OriginalAiryLaurentAlgebra n a))
        (originalAiryLaurentToAffine n a)
        (actualSpecNormProjectionSquare OriginalAiryReciprocalBase.laurentCoordinate (originalAiryAffineOverlapHom n a).toRingHom
          (positiveOverlap_base n a))
        (overlapUnitSheafNorm n a) :=
  actualSpecAffineUnitSheafNormDiagram OriginalAiryReciprocalBase.laurentCoordinate (originalAiryAffineOverlapHom n a).toRingHom
    (positiveOverlap_base n a) (positiveNorm_overlap n a)

def inverseChartUnitNormRestriction (n : ℕ) (a : K) :=
  nativeSchemeOpenChartUnitNormRestriction OriginalAiryReciprocalBase.affine
    (originalAiryNormalGlobalCoverMap n a) (originalAiryNormalInverseCoverMap n a) (originalAiryNormalInverseToGlobal n a) (originalAiryNormalGlobalCover_inverse_cartesian n a).w
    (inverseUnitSheafNorm n a)

def positiveChartUnitNormRestriction (n : ℕ) (a : K) :=
  nativeSchemeOpenChartUnitNormRestriction OriginalAiryReciprocalBase.infinity
    (originalAiryNormalGlobalCoverMap n a) (originalAiryAffineCoverMap n a) (originalAiryNormalAffineToGlobal n a) (originalAiryNormalGlobalCover_affine_cartesian n a).w
    (positiveUnitSheafNorm n a)

private theorem chartUnitNormRestriction_congr
    {X Y A B : Scheme} (p : X ⟶ Y) (q : A ⟶ B)
    (b c : A ⟶ X) (i j : B ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion j]
    (h : b ≫ p = q ≫ i) (t : c ≫ p = q ≫ j)
    (N : nativeSchemeUnitPushforward q ⟶ ringUnitsSheaf B.sheaf)
    (hb : b = c) (hi : i = j) (W : Y.Opens)
    (hW : W ≤ i.opensRange) (hV : W ≤ j.opensRange) :
    (nativeSchemeOpenChartUnitNormRestriction i p q b h N).app (op ⟨W, hW⟩) =
      (nativeSchemeOpenChartUnitNormRestriction j p q c t N).app (op ⟨W, hV⟩) := by
  subst c
  subst j
  rfl

theorem chartUnitNorm_compatible (n : ℕ) (a : K)
    (W : (OriginalAiryReciprocalBase.base (K := K)).Opens)
    (hW : W ≤ OriginalAiryReciprocalBase.affine.opensRange)
    (hV : W ≤ OriginalAiryReciprocalBase.infinity.opensRange) :
    (inverseChartUnitNormRestriction n a).app (op ⟨W, hW⟩) =
      (positiveChartUnitNormRestriction n a).app (op ⟨W, hV⟩) := by
  have hWK : W ≤ (OriginalAiryReciprocalBase.negative (K := K) ≫ OriginalAiryReciprocalBase.affine).opensRange := by
    rw [OriginalAiryReciprocalBase.nativeReciprocalOverlap_range]
    exact le_inf hW hV
  have hVL : W ≤ (OriginalAiryReciprocalBase.positive (K := K) ≫ OriginalAiryReciprocalBase.infinity).opensRange := by
    intro y hy
    have hyK := hWK hy
    change ∃ z, (OriginalAiryReciprocalBase.negative ≫ OriginalAiryReciprocalBase.affine) z = y at hyK
    change ∃ z, (OriginalAiryReciprocalBase.positive ≫ OriginalAiryReciprocalBase.infinity) z = y
    obtain ⟨z, hz⟩ := hyK
    exact ⟨z, (congrArg (fun f : Spec (CommRingCat.of K[T;T⁻¹]) ⟶ OriginalAiryReciprocalBase.base => f z)
      (pushout.condition (f := OriginalAiryReciprocalBase.negative (K := K)) (g := OriginalAiryReciprocalBase.positive))).symm.trans hz⟩
  let p := originalAiryNormalGlobalCoverMap n a
  let r := actualFiniteFreeAffineProjection K[T;T⁻¹] (OriginalAiryLaurentAlgebra n a)
  let b := (originalAiryNormalInverseToGlobal n a)
  let c := (originalAiryNormalAffineToGlobal n a)
  let M := overlapUnitSheafNorm n a
  have hA : originalAiryLaurentToNormalInverse n a ≫ (originalAiryNormalInverseCoverMap n a) = r ≫ OriginalAiryReciprocalBase.negative :=
    actualSpecNormProjectionSquare OriginalAiryReciprocalBase.oppositeCoordinate (originalAiryNormalOverlapHom n a)
      (originalAiryNormalOverlapHom_base n a)
  have hB : originalAiryLaurentToAffine n a ≫ (originalAiryAffineCoverMap n a) = r ≫ OriginalAiryReciprocalBase.positive :=
    actualSpecNormProjectionSquare OriginalAiryReciprocalBase.laurentCoordinate (originalAiryAffineOverlapHom n a).toRingHom
      (positiveOverlap_base n a)
  have hAR := nativeSchemeChartRefinedSquare p (originalAiryNormalInverseCoverMap n a) r
    b (originalAiryLaurentToNormalInverse n a) OriginalAiryReciprocalBase.affine OriginalAiryReciprocalBase.negative
    (originalAiryNormalGlobalCover_inverse_cartesian n a).w hA
  have hBR := nativeSchemeChartRefinedSquare p (originalAiryAffineCoverMap n a) r
    c (originalAiryLaurentToAffine n a) OriginalAiryReciprocalBase.infinity OriginalAiryReciprocalBase.positive
    (originalAiryNormalGlobalCover_affine_cartesian n a).w hB
  calc
    (inverseChartUnitNormRestriction n a).app (op ⟨W, hW⟩) =
        (nativeSchemeOpenChartUnitNormRestriction (OriginalAiryReciprocalBase.negative ≫ OriginalAiryReciprocalBase.affine)
          p r (originalAiryLaurentToNormalInverse n a ≫ b) hAR M).app (op ⟨W, hWK⟩) :=
      nativeSchemeOpenChartUnitNormRestriction_refinement p (originalAiryNormalInverseCoverMap n a) r
        b (originalAiryLaurentToNormalInverse n a) OriginalAiryReciprocalBase.affine OriginalAiryReciprocalBase.negative
        (inverseUnitSheafNorm n a) M
        (originalAiryNormalGlobalCover_inverse_cartesian n a).w hA
        (inverseUnitSheafNorm_overlap n a) W hW hWK
    _ = (nativeSchemeOpenChartUnitNormRestriction (OriginalAiryReciprocalBase.positive ≫ OriginalAiryReciprocalBase.infinity)
          p r (originalAiryLaurentToAffine n a ≫ c) hBR M).app (op ⟨W, hVL⟩) :=
      chartUnitNormRestriction_congr p r (originalAiryLaurentToNormalInverse n a ≫ b) (originalAiryLaurentToAffine n a ≫ c)
        (OriginalAiryReciprocalBase.negative ≫ OriginalAiryReciprocalBase.affine)
        (OriginalAiryReciprocalBase.positive ≫ OriginalAiryReciprocalBase.infinity) hAR hBR M
        ((pushout.condition (f := originalAiryLaurentToNormalInverse n a) (g := originalAiryLaurentToAffine n a))) (pushout.condition (f := OriginalAiryReciprocalBase.negative (K := K)) (g := OriginalAiryReciprocalBase.positive)) W hWK hVL
    _ = (positiveChartUnitNormRestriction n a).app (op ⟨W, hV⟩) :=
      (nativeSchemeOpenChartUnitNormRestriction_refinement p (originalAiryAffineCoverMap n a) r
        c (originalAiryLaurentToAffine n a) OriginalAiryReciprocalBase.infinity OriginalAiryReciprocalBase.positive
        (positiveUnitSheafNorm n a) M
        (originalAiryNormalGlobalCover_affine_cartesian n a).w hB
        (positiveUnitSheafNorm_overlap n a) W hV hVL).symm

def unitSheafNorm (n : ℕ) (a : K) : nativeSchemeUnitPushforward (originalAiryNormalGlobalCoverMap n a) ⟶
    ringUnitsSheaf (OriginalAiryReciprocalBase.base (K := K)).sheaf :=
  ⟨nativeBinaryOpenSheafHom_glue
    (nativeSchemeUnitPushforward (originalAiryNormalGlobalCoverMap n a)).obj
    (ringUnitsSheaf (OriginalAiryReciprocalBase.base (K := K)).sheaf)
    OriginalAiryReciprocalBase.affine.opensRange OriginalAiryReciprocalBase.infinity.opensRange
    (inverseChartUnitNormRestriction n a) (positiveChartUnitNormRestriction n a)
    (chartUnitNorm_compatible n a) OriginalAiryReciprocalBase.nativeReciprocalCharts_cover⟩

def nativePicardNorm (n : ℕ) (a : K) : NativeGeometricPicard (originalAiryNormalGlobalScheme n a) →
    NativeGeometricPicard (OriginalAiryReciprocalBase.base (K := K)) :=
  fun x => nativeZariskiHOneGeometricPicardAddEquiv (OriginalAiryReciprocalBase.base (K := K))
    (Sheaf.H.map (unitSheafNorm n a) 1 (directImagePicardClass n a x))

theorem nativePicardNorm_add (n : ℕ) (a : K) (x y : NativeGeometricPicard (originalAiryNormalGlobalScheme n a)) :
    nativePicardNorm n a (x + y) = nativePicardNorm n a x + nativePicardNorm n a y := by
  have hd : directImagePicardClass n a (x + y) = directImagePicardClass n a x + directImagePicardClass n a y :=
    (directImagePicardClassAddHom n a).map_add x y
  unfold nativePicardNorm
  rw [hd, map_add, map_add]

def nativePicardNormAddHom (n : ℕ) (a : K) : NativeGeometricPicard (originalAiryNormalGlobalScheme n a) →+
    NativeGeometricPicard (OriginalAiryReciprocalBase.base (K := K)) :=
  AddMonoidHom.mk' (nativePicardNorm n a) (nativePicardNorm_add n a)

end Suzuki.OriginalAiryNativeNorm
