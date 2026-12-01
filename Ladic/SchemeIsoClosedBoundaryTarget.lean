/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientSchemeIsoPullback
public import Ladic.CoefficientUnitAdjunctionComposition
public import Ladic.CoefficientClosedComparison

/-! Domain change of a closed boundary by a scheme isomorphism preserves
the original geometric inverse/direct-image unit and therefore the
canonical open-boundary comparison. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (K : Type u) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
  {Z V X U : Scheme.{u}} (e : Z ≅ V) (i : V ⟶ X)

instance largeCoefficientSchemeIsoPullbackAdjunction_unit_isIso :
    IsIso (largeCoefficientPullbackAdjunction K e.hom).unit :=
  Adjunction.unit_isIso_of_L_fully_faithful
    (largeCoefficientPullbackAdjunction K e.hom)

def largeCoefficientSchemeIsoClosedTarget
    (M : SheafOfModules.{u+1} (largeCoefficientRing X K)) :
    (largeCoefficientPushforward K (e.hom ≫ i)).obj
        ((largeCoefficientPullback K (e.hom ≫ i)).obj M) ≅
      (largeCoefficientPushforward K i).obj ((largeCoefficientPullback K i).obj M) :=
  (largeCoefficientPushforward K (e.hom ≫ i)).mapIso
      ((largeCoefficientPullbackCompIso K e.hom i).app M).symm ≪≫
    ((largeCoefficientPushforwardCompIso K e.hom i).symm.app
      ((largeCoefficientPullback K e.hom).obj ((largeCoefficientPullback K i).obj M))) ≪≫
    (largeCoefficientPushforward K i).mapIso
      (asIso ((largeCoefficientPullbackAdjunction K e.hom).unit.app
        ((largeCoefficientPullback K i).obj M))).symm

theorem largeCoefficientSchemeIsoClosedTarget_unit
    (M : SheafOfModules.{u+1} (largeCoefficientRing X K)) :
    (largeCoefficientPullbackAdjunction K (e.hom ≫ i)).unit.app M ≫
        (largeCoefficientSchemeIsoClosedTarget K e i M).hom =
      (largeCoefficientPullbackAdjunction K i).unit.app M := by
  apply (cancel_mono (largeCoefficientSchemeIsoClosedTarget K e i M).inv).mp
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simpa only [largeCoefficientSchemeIsoClosedTarget, Iso.trans_inv,
    Iso.symm_inv, Iso.app_inv, Iso.app_hom, Functor.mapIso_inv,
    asIso_hom, Category.assoc] using
    (largeCoefficientPullbackAdjunction_unit_comp K e.hom i M).symm

theorem largeCoefficientDisjointBoundaryComparison_schemeIsoTarget
    (j : U ⟶ X) [IsOpenImmersion j]
    (h : Disjoint (Set.range j) (Set.range (e.hom ≫ i)))
    (h' : Disjoint (Set.range j) (Set.range i))
    (M : SheafOfModules.{u+1} (largeCoefficientRing X K)) :
    (largeCoefficientDisjointBoundaryComparison K j (e.hom ≫ i) h).app M ≫
        (largeCoefficientSchemeIsoClosedTarget K e i M).hom =
      (largeCoefficientDisjointBoundaryComparison K j i h').app M := by
  apply (cancel_epi (cokernel.π
    ((largeCoefficientOpenExtensionAdjunction K j).counit.app M))).mp
  change (largeCoefficientOpenBoundaryProjection K j).app M ≫
      ((largeCoefficientDisjointBoundaryComparison K j (e.hom ≫ i) h).app M ≫
        (largeCoefficientSchemeIsoClosedTarget K e i M).hom) =
    (largeCoefficientOpenBoundaryProjection K j).app M ≫
      (largeCoefficientDisjointBoundaryComparison K j i h').app M
  rw [← Category.assoc, largeCoefficientDisjointBoundaryComparison_factor,
    largeCoefficientSchemeIsoClosedTarget_unit,
    largeCoefficientDisjointBoundaryComparison_factor]

end Ladic
