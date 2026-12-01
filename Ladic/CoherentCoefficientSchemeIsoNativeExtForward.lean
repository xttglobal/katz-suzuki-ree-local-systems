/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.CoherentCoefficientSchemeIsoNativeExtCohomology
import Ladic.ForwardGlobalCohomologyTransport

/-! Compare the source Ext map with the same forward coefficient action,
using the underlying-sheaf square. -/
noncomputable section
namespace Ladic
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
variable (L : Type u) [CommRing L] [Module.IsTorsionFree ℤ L]
  [TopologicalSpace L] [IsTopologicalRing L] {X : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local irreducible] largeCoefficientGlobalCohomology
  torsionFreeGlobalCohomologyForgetDerivedIso coefficientGlobalCohomologyExtAddEquiv
  proetaleAbSchemeIsoExtMap coefficientPushforwardGlobalCohomologyIso
  largeCoefficientPushforwardUnderlyingIso

theorem coefficientSchemeIsoNativeExt_forward
    (e : X ≅ X) (M : SheafOfModules.{u+1} (largeCoefficientRing X L))
    (a : M ⟶ (largeCoefficientPushforward L e.hom).obj M) (n : ℕ)
    (x : (largeCoefficientGlobalCohomology L X n).obj M) :
    proetaleAbSchemeIsoExtMap e
      ((SheafOfModules.toSheaf.{u+1} (largeCoefficientRing X L)).obj M) n
      (coefficientGlobalCohomologyExtAddEquiv L X M n
        ((coefficientPushforwardGlobalCohomologyIso L e.hom n).hom.app M
          ((largeCoefficientGlobalCohomology L X n).map a x))) =
    Sheaf.H.map
      ((SheafOfModules.toSheaf.{u+1} (largeCoefficientRing X L)).map a ≫
        (largeCoefficientPushforwardUnderlyingIso L e.hom).hom.app M) n
      (coefficientGlobalCohomologyExtAddEquiv L X M n x) := by
  let U := SheafOfModules.toSheaf.{u+1} (largeCoefficientRing X L)
  let PM := (largeCoefficientPushforward L e.hom).obj M
  let δ := (largeCoefficientPushforwardUnderlyingIso L e.hom).hom.app M
  have h := (congrFun (coefficientSchemeIsoNativeExtCohomology_transport L e M n)
    ((largeCoefficientGlobalCohomology L X n).map a x)).symm.trans
      (coefficientSchemeIsoExtTargetCoordinate_apply L e M n
        ((largeCoefficientGlobalCohomology L X n).map a x))
  change proetaleAbSchemeIsoExtMap e (U.obj M) n
      (coefficientGlobalCohomologyExtAddEquiv L X M n
        ((coefficientPushforwardGlobalCohomologyIso L e.hom n).hom.app M
          ((largeCoefficientGlobalCohomology L X n).map a x))) =
      Sheaf.H.map δ n (coefficientGlobalCohomologyExtAddEquiv L X PM n
        ((largeCoefficientGlobalCohomology L X n).map a x)) at h
  have hn := coefficientGlobalCohomologyForget_naturality L X a n x
  calc
    _ = Sheaf.H.map δ n (coefficientGlobalCohomologyExtAddEquiv L X PM n
        ((largeCoefficientGlobalCohomology L X n).map a x)) := h
    _ = Sheaf.H.map δ n (Sheaf.H.map (U.map a) n
        (coefficientGlobalCohomologyExtAddEquiv L X M n x)) :=
      congrArg (Sheaf.H.map δ n) hn
    _ = _ := (Sheaf.H.map_comp_apply (U.map a) δ _).symm

end Ladic
