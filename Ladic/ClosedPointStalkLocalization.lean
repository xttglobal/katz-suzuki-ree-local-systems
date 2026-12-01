/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.LocalSpecOpenChart
public import Ladic.SchemeLocalizedStalk

/-! A local affine target whose closed-point stalk map is an isomorphism is
the localization at the contracted maximal ideal, in the algebra. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency false

theorem localization_of_closedPoint_stalk_isIso (S R : CommRingCat.{u})
    [Algebra S R] [IsLocalRing R]
    [IsIso ((Spec.map (CommRingCat.ofHom (algebraMap S R))).stalkMap
      (IsLocalRing.closedPoint R))] :
    IsLocalization ((IsLocalRing.maximalIdeal R).comap (algebraMap S R)).primeCompl R := by
  let f := CommRingCat.ofHom (algebraMap S R)
  let p := localizationPoint S R
  letI : Algebra S ((Spec S).presheaf.stalk p) := StructureSheaf.stalkAlgebra S p
  letI : IsLocalization p.asIdeal.primeCompl ((Spec S).presheaf.stalk p) :=
    StructureSheaf.IsLocalization.to_stalk S p
  haveI : IsIso (Scheme.stalkClosedPointTo (Spec.map f)) := by
    change IsIso ((Spec.map f).stalkMap (IsLocalRing.closedPoint R) ≫
      (stalkClosedPointIso R).hom)
    infer_instance
  have hs : StructureSheaf.toStalk S p ≫ (Spec.map f).stalkMap
      (IsLocalRing.closedPoint R) = f ≫ StructureSheaf.toStalk R
        (IsLocalRing.closedPoint R) := stalkMap_toStalk f _
  have ht : StructureSheaf.toStalk S p ≫ Scheme.stalkClosedPointTo (Spec.map f) = f := by
    change StructureSheaf.toStalk S p ≫
      ((Spec.map f).stalkMap (IsLocalRing.closedPoint R) ≫ (stalkClosedPointIso R).hom) = f
    rw [← Category.assoc, hs, Category.assoc, ← stalkClosedPointIso_inv R,
      Iso.inv_hom_id, Category.comp_id]
  let e : (Spec S).presheaf.stalk p ≃ₐ[S] R :=
    { (asIso (Scheme.stalkClosedPointTo (Spec.map f))).commRingCatIsoToRingEquiv with
      commutes' := fun s => congrArg (fun g : S ⟶ R => g s) ht }
  exact IsLocalization.isLocalization_of_algEquiv p.asIdeal.primeCompl e

/-- The chart's local algebra is a prime localization whenever the original stalk map is iso. -/
theorem localSpecOpenChartRingMap_localization {R S : CommRingCat.{u}} [IsLocalRing R]
    {X : Scheme.{u}} (i : Spec S ⟶ X) [IsOpenImmersion i] (f : Spec R ⟶ X)
    (hx : f (IsLocalRing.closedPoint R) ∈ Set.range i)
    [IsIso (f.stalkMap (IsLocalRing.closedPoint R))] :
    letI := (localSpecOpenChartRingMap i f hx).hom.toAlgebra
    IsLocalization ((IsLocalRing.maximalIdeal R).comap
      (localSpecOpenChartRingMap i f hx).hom).primeCompl R := by
  letI := (localSpecOpenChartRingMap i f hx).hom.toAlgebra
  haveI : IsIso ((Spec.map (localSpecOpenChartRingMap i f hx)).stalkMap
      (IsLocalRing.closedPoint R)) := by
    rw [localSpecOpenChartRingMap_spec]
    exact localSpecOpenChartLift_stalkMap_isIso i f hx
  exact localization_of_closedPoint_stalk_isIso S R

end Ladic
