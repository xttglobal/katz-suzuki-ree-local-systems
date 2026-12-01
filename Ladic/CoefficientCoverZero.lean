/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientOpenPullback
public import Ladic.ModuleLocalEpi
public import Ladic.ProetaleEtaleFamily

@[expose] public section
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Vanishing of a coefficient module can be checked on a jointly
surjective étale family, using the geometric inverse images. -/
theorem largeCoefficient_isZero_of_etale_cover
    {X : Scheme.{u}} (K : Type u) [CommRing K]
    [TopologicalSpace K] [IsTopologicalRing K]
    {I : Type v} (U : I → X.ProEt) [∀ i, Etale (U i).hom]
    (hs : ∀ x : X, ∃ i, x ∈ Set.range (U i).hom)
    (M : SheafOfModules.{u + 1} (largeCoefficientRing X K))
    (h : ∀ i, IsZero ((largeCoefficientPullback K (U i).hom).obj M)) :
    IsZero M := by
  apply (IsZero.iff_id_eq_zero M).mpr
  apply module_hom_ext_of_coversTop (proetale_etale_family_coversTop U hs)
  intro i
  let E := (proetaleSliceModuleEquivalence.{u,u + 1,u + 1}
    (U i) (ULift.{u + 1} K)).functor
  have hz : IsZero (E.obj (M.over (U i))) :=
    (h i).of_iso ((largeCoefficientSliceRestrictionIsoPullback K (U i)).app M)
  apply E.map_injective
  exact hz.eq_of_src _ _

end Ladic
