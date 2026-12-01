/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SchemeLocalizedStalk

/-! The canonical stalk map of a local localization is an isomorphism at the
closed point, without assuming the localization is an open immersion. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u

local instance localizationMapStalkAlgebra (R : CommRingCat.{u}) (x : Spec R) :
    Algebra R ((Spec R).presheaf.stalk x) := StructureSheaf.stalkAlgebra R x
local instance localizationMapStalkLocalization (R : CommRingCat.{u}) (x : Spec R) :
    IsLocalization.AtPrime ((Spec R).presheaf.stalk x) x.asIdeal :=
  StructureSheaf.IsLocalization.to_stalk R x

set_option backward.isDefEq.respectTransparency false in
theorem localizedStalkClosedPointTo_eq (R A : CommRingCat.{u})
    [Algebra R A] [IsLocalRing A] (M : Submonoid R) [IsLocalization M A] :
    Scheme.stalkClosedPointTo (Spec.map (CommRingCat.ofHom (algebraMap R A))) =
      CommRingCat.ofHom (localizedStalkEquiv R A M).toRingHom := by
  let f := CommRingCat.ofHom (algebraMap R A)
  have hs : StructureSheaf.toStalk R (localizationPoint R A) ≫
      (Spec.map f).stalkMap (IsLocalRing.closedPoint A) =
        f ≫ StructureSheaf.toStalk A (IsLocalRing.closedPoint A) :=
    stalkMap_toStalk f (IsLocalRing.closedPoint A)
  have ht : StructureSheaf.toStalk R (localizationPoint R A) ≫
      Scheme.stalkClosedPointTo (Spec.map f) = f := by
    change StructureSheaf.toStalk R (localizationPoint R A) ≫
      ((Spec.map f).stalkMap (IsLocalRing.closedPoint A) ≫ (stalkClosedPointIso A).hom) = f
    rw [← Category.assoc, hs, Category.assoc]
    rw [← stalkClosedPointIso_inv A, Iso.inv_hom_id, Category.comp_id]
  apply CommRingCat.Hom.ext
  change (Scheme.stalkClosedPointTo (Spec.map f)).hom = (localizedStalkEquiv R A M).toRingHom
  letI : Algebra R ((Spec (.of R)).presheaf.stalk
      ((Spec.map f) (IsLocalRing.closedPoint (CommRingCat.of A)))) :=
    StructureSheaf.stalkAlgebra R _
  letI : IsLocalization (localizationPoint R A).asIdeal.primeCompl
      ((Spec (.of R)).presheaf.stalk ((Spec.map f) (IsLocalRing.closedPoint (CommRingCat.of A)))) :=
    StructureSheaf.IsLocalization.to_stalk R _
  apply IsLocalization.ringHom_ext (localizationPoint R A).asIdeal.primeCompl
  apply RingHom.ext
  intro r
  change Scheme.stalkClosedPointTo (Spec.map f)
      (StructureSheaf.toStalk R (localizationPoint R A) r) =
    localizedStalkEquiv R A M (StructureSheaf.toStalk R (localizationPoint R A) r)
  rw [localizedStalkEquiv_toStalk]
  exact congrArg (fun g : R ⟶ A => g r) ht

theorem localizedStalkMap_closedPoint_isIso (R A : CommRingCat.{u})
    [Algebra R A] [IsLocalRing A] (M : Submonoid R) [IsLocalization M A] :
    IsIso ((Spec.map (CommRingCat.ofHom (algebraMap R A))).stalkMap
      (IsLocalRing.closedPoint A)) := by
  have hi : IsIso (Scheme.stalkClosedPointTo
      (Spec.map (CommRingCat.ofHom (algebraMap R A)))) := by
    rw [localizedStalkClosedPointTo_eq R A M]
    exact inferInstanceAs (IsIso (localizedStalkEquiv R A M).toCommRingCatIso.hom)
  haveI : IsIso (((Spec.map (CommRingCat.ofHom (algebraMap R A))).stalkMap
      (IsLocalRing.closedPoint A)) ≫ (stalkClosedPointIso A).hom) := hi
  exact IsIso.of_isIso_comp_right _ (stalkClosedPointIso A).hom

end Ladic
