/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeCohomologyDerivedCenter
import ReeFourierGrossStalk
import Ladic.ContinuousCoefficientModuleCentralScalars

/-! Scalar naturality for the geometric-point fibre of a compact direct
image. Constant sections commute with direct images and their adjoint
pullbacks, extension by zero, and passage to derived functors. -/
noncomputable section
namespace Katz.CoverCharacter
open Ladic AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 500000
set_option autoImplicit false

variable (L : Type) [Field L] [TopologicalSpace L] [IsTopologicalRing L]

private theorem lift_scalar
    {X : Scheme} (M : SheafOfModules.{0} (coefficientRing X L)) (c : L) :
    (coefficientModuleLiftFunctor X L).map (coefficientScalar M c) =
      coefficientScalar ((coefficientModuleLiftFunctor X L).obj M) (ULift.up c) := by
  ext V s
  rfl

private theorem restriction_scalar {U X : Scheme} (j : U ⟶ X) [IsOpenImmersion j]
    (M : SheafOfModules.{1} (largeCoefficientRing X L)) (c : L) :
    (largeCoefficientOpenRestriction L j).map (coefficientScalar M (ULift.up c)) =
      coefficientScalar ((largeCoefficientOpenRestriction L j).obj M) (ULift.up c) := by
  ext V s
  rfl

/-- Constant scalars commute with extension by zero by its adjunction
and the scalar naturality of the unit. -/
private theorem extension_scalar {U X : Scheme} (j : U ⟶ X) [IsOpenImmersion j]
    (M : SheafOfModules.{1} (largeCoefficientRing U L)) (c : L) :
    (largeCoefficientOpenExtension L j).map (coefficientScalar M (ULift.up c)) =
      coefficientScalar ((largeCoefficientOpenExtension L j).obj M) (ULift.up c) := by
  let I := largeCoefficientOpenExtension L j
  let R := largeCoefficientOpenRestriction L j
  let adj := largeCoefficientOpenExtensionAdjunction L j
  apply (adj.homEquiv M (I.obj M)).injective
  change adj.unit.app M ≫ R.map (I.map (coefficientScalar M (ULift.up c))) =
    adj.unit.app M ≫ R.map (coefficientScalar (I.obj M) (ULift.up c))
  have hη : coefficientScalar M (ULift.up c) ≫ adj.unit.app M =
      adj.unit.app M ≫ R.map (I.map (coefficientScalar M (ULift.up c))) := by
    simpa only [Functor.id_map, Functor.comp_map] using
      adj.unit.naturality (coefficientScalar M (ULift.up c))
  rw [← hη, restriction_scalar L j]
  exact coefficientScalar_naturality (adj.unit.app M) (ULift.up c)

private theorem pushforward_scalar {X Y : Scheme} (f : X ⟶ Y)
    (M : SheafOfModules.{1} (largeCoefficientRing X L)) (c : L) :
    (largeCoefficientPushforward L f).map (coefficientScalar M (ULift.up c)) =
      coefficientScalar ((largeCoefficientPushforward L f).obj M) (ULift.up c) := by
  ext V s
  rfl

private theorem pullback_scalar {X Y : Scheme} (f : X ⟶ Y)
    (M : SheafOfModules.{1} (largeCoefficientRing Y L)) (c : L) :
    (largeCoefficientPullback L f).map (coefficientScalar M (ULift.up c)) =
      coefficientScalar ((largeCoefficientPullback L f).obj M) (ULift.up c) := by
  let I := largeCoefficientPullback L f
  let R := largeCoefficientPushforward L f
  let adj := largeCoefficientPullbackAdjunction L f
  apply (adj.homEquiv M (I.obj M)).injective
  change adj.unit.app M ≫ R.map (I.map (coefficientScalar M (ULift.up c))) =
    adj.unit.app M ≫ R.map (coefficientScalar (I.obj M) (ULift.up c))
  have hη : coefficientScalar M (ULift.up c) ≫ adj.unit.app M =
      adj.unit.app M ≫ R.map (I.map (coefficientScalar M (ULift.up c))) :=
    adj.unit.naturality (coefficientScalar M (ULift.up c))
  rw [← hη, pushforward_scalar L f]
  exact coefficientScalar_naturality (adj.unit.app M) (ULift.up c)

private theorem higherDirect_scalar {X Y : Scheme} (f : X ⟶ Y)
    (M : SheafOfModules.{1} (largeCoefficientRing X L)) (c : L) (n : ℕ) :
    (largeCoefficientHigherDirectImage L f n).map (coefficientScalar M (ULift.up c)) =
      coefficientScalar ((largeCoefficientHigherDirectImage L f n).obj M) (ULift.up c) :=
  Katz.DerivedCenter.onRightDerived (largeCoefficientPushforward L f)
    (continuousCoefficientModuleScalarNatural L X c) (continuousCoefficientModuleScalarNatural L Y c)
    (fun N => pushforward_scalar L f N c) M n

abbrev coverFibreFunctor {X Xplus S B : Scheme} (j : X ⟶ Xplus) [IsOpenImmersion j]
    (p : Xplus ⟶ S) (c : ProetaleCompactification p) (b : B ⟶ S) (n : ℕ) :=
  coefficientModuleLiftFunctor X L ⋙ largeCoefficientOpenExtension L j ⋙
    relativeCompactificationCohomologyFunctor L p c n ⋙ Suzuki.pointSections L b

instance coverFibreFunctor_additive {X Xplus S B : Scheme} (j : X ⟶ Xplus) [IsOpenImmersion j]
    (p : Xplus ⟶ S) (c : ProetaleCompactification p) (b : B ⟶ S) (n : ℕ) :
    (coverFibreFunctor L j p c b n).Additive := by
  letI : (largeCoefficientPullback L b).Additive := by
    letI := (largeCoefficientPullbackAdjunction L b).isLeftAdjoint
    letI : HasBinaryBiproducts (SheafOfModules.{1} (largeCoefficientRing S L)) :=
      HasBinaryBiproducts.of_hasBinaryProducts
    letI := preservesBinaryBiproducts_of_preservesBinaryCoproducts (largeCoefficientPullback L b)
    exact Functor.additive_of_preservesBinaryBiproducts _
  unfold coverFibreFunctor Suzuki.pointSections
  infer_instance

theorem coverFibreFunctor_scalar {X Xplus S B : Scheme} (j : X ⟶ Xplus) [IsOpenImmersion j]
    (p : Xplus ⟶ S) (c : ProetaleCompactification p) (b : B ⟶ S) (n : ℕ)
    (M : SheafOfModules.{0} (coefficientRing X L)) (a : L) :
    (coverFibreFunctor L j p c b n).map (coefficientScalar M a) =
      a • 𝟙 ((coverFibreFunctor L j p c b n).obj M) := by
  dsimp only [coverFibreFunctor, relativeCompactificationCohomologyFunctor,
    Suzuki.pointSections, Functor.comp_map, Functor.comp_obj]
  rw [lift_scalar, extension_scalar, extension_scalar, higherDirect_scalar, pullback_scalar]
  exact continuousCoefficientGlobalSectionsScalar L B a _

end Katz.CoverCharacter
