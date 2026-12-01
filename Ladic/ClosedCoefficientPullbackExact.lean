/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleJacobsonClosedModuleUnit
public import Ladic.ModuleSheafExact
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (R : Type u) [CommRing R] (I : Ideal R)
  (K : Type (u + 1)) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [T1Space K]

/-- The constructed affine closed inverse image is left exact: its
underlying additive sheaf is precomposition followed by sheafification.
The coefficient comparison has already been proved locally bijective. -/
instance indEtaleHenselizationModulePullback_preservesFiniteLimits :
    PreservesFiniteLimits (indEtaleHenselizationModulePullback R I K) := by
  let L := indEtaleHenselizationModulePullback R I K
  let U := SheafOfModules.toSheaf.{u + 1} (indEtaleCoefficientRing (R ⧸ I) K)
  haveI : ReflectsFiniteLimits U :=
    { reflects := fun J _ _ => reflectsLimitsOfShape_of_reflectsIsomorphisms }
  haveI : PreservesFiniteLimits (L ⋙ U) :=
    preservesFiniteLimits_of_natIso (indEtaleHenselizationModuleForgetIso R I K).symm
  exact preservesFiniteLimits_of_reflects_of_preserves L U

/-- Left exactness of geometric coefficient inverse image along Spec(R/I) →
Spec(R), transported through the proved dense-site equivalences. -/
instance coefficientClosedPullback_preservesFiniteLimits :
    PreservesFiniteLimits (coefficientModulePullback K
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))) := by
  let L := (indEtaleCoefficientModuleEquivalence R K).functor ⋙
    indEtaleHenselizationModulePullback R I K ⋙
      (indEtaleCoefficientModuleEquivalence (R ⧸ I) K).inverse
  haveI : PreservesFiniteLimits L := inferInstance
  exact preservesFiniteLimits_of_natIso
    (Adjunction.leftAdjointUniq (indEtaleGeometricModuleAdjunction R I K)
      (coefficientModulePullbackAdjunction K
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))))

instance coefficientClosedPullback_preservesMonomorphisms :
    (coefficientModulePullback K
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).PreservesMonomorphisms := by
  infer_instance

instance coefficientClosedPullback_additive :
    (coefficientModulePullback K
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).Additive := by
  unfold coefficientModulePullback
  infer_instance

/-- Closed inverse image is exact on coefficient module sheaves. Finite
limits come from henselization; colimits come from its geometric
adjunction. The closed ideal need not be finitely generated. -/
instance coefficientClosedPullback_preservesHomology :
    (coefficientModulePullback K
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).PreservesHomology := by
  let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  haveI : (coefficientModulePullback K i).IsLeftAdjoint :=
    (coefficientModulePullbackAdjunction K i).isLeftAdjoint
  exact Functor.preservesHomology_of_preservesEpis_and_kernels _

/-- Consequently the specified geometric closed direct image preserves
injective module sheaves. This uses the inverse-image adjunction. -/
instance coefficientClosedPushforward_preservesInjectiveObjects :
    (coefficientPushforward (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) K).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (coefficientModulePullbackAdjunction K
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))))

/-- Exact inverse image carries every short exact sequence to a short
exact sequence on the closed subscheme. -/
theorem coefficientClosedPullback_shortExact
    (S : ShortComplex (SheafOfModules.{u + 1} (coefficientRing (Spec (.of R)) K)))
    (hS : S.ShortExact) :
    (S.map (coefficientModulePullback K
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))))).ShortExact := by
  let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  haveI : (coefficientModulePullback K i).IsLeftAdjoint :=
    (coefficientModulePullbackAdjunction K i).isLeftAdjoint
  exact hS.map_of_exact (coefficientModulePullback K i)

section LargeCoefficients
variable (k : Type u) [CommRing k] [TopologicalSpace k] [IsTopologicalRing k] [T1Space k]

/-- The same left exactness in the lifted coefficient API used by the
geometric localization and Fourier constructions. -/
instance largeCoefficientClosedPullback_preservesFiniteLimits :
    PreservesFiniteLimits (largeCoefficientPullback k
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))) :=
  coefficientClosedPullback_preservesFiniteLimits R I (ULift.{u + 1} k)

instance largeCoefficientClosedPullback_preservesMonomorphisms :
    (largeCoefficientPullback k
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).PreservesMonomorphisms := by
  infer_instance

instance largeCoefficientClosedPullback_additive :
    (largeCoefficientPullback k
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).Additive :=
  coefficientClosedPullback_additive R I (ULift.{u + 1} k)

instance largeCoefficientClosedPullback_preservesHomology :
    (largeCoefficientPullback k
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).PreservesHomology :=
  coefficientClosedPullback_preservesHomology R I (ULift.{u + 1} k)

instance largeCoefficientClosedPushforward_preservesInjectiveObjects :
    (largeCoefficientPushforward k
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).PreservesInjectiveObjects :=
  coefficientClosedPushforward_preservesInjectiveObjects R I (ULift.{u + 1} k)

/-- In particular an injective on the closed pro-etale site remains
injective after geometric direct image to Spec R. -/
theorem largeCoefficientClosedPushforward_injective
    (M : SheafOfModules.{u + 1} (largeCoefficientRing (Spec (.of (R ⧸ I))) k))
    [Injective M] :
    Injective ((largeCoefficientPushforward k
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).obj M) := by
  infer_instance

end LargeCoefficients
end Ladic
