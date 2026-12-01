/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.InverseImageAdjunctionDerivedCoefficientPullback
import Ladic.CoherentCoefficientSchemeIsoForgetDerivedSquare
import Ladic.NativeProetaleOpenInverseImageInjectives
import ReeCohomologyFiniteCoefficients
import Ladic.CoefficientUnitForwardMap
import Ladic.CoefficientPushforwardUnderlyingSheaf

/-! The finite-field coefficient comparison commutes with pullback on the
module-sheaf derived global sections. The argument extends the
rational-coefficient case to a characteristic-zero normed field. -/
noncomputable section
namespace Katz.FiniteCoefficients
open Ladic
open CategoryTheory Limits CategoryTheory.Abelian Opposite AlgebraicGeometry
  AlgebraicGeometry.Scheme
set_option autoImplicit false
set_option maxRecDepth 2500
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits
attribute [local irreducible] largeCoefficientGlobalCohomology
  largeCoefficientGlobalCohomologyForgetAddEquiv

variable (X : Scheme.{0}) (L : Type) [NormedField L] [CharZero L] (n : ℕ)

abbrev unitModule := SheafOfModules.unit (largeCoefficientRing X L)
abbrev nativeUnitH := (largeCoefficientGlobalCohomology L X n).obj (unitModule X L)

def fieldForgetAddEquiv : nativeUnitH X L n ≃+ ContinuousFieldCohomology X L n :=
  largeCoefficientGlobalCohomologyForgetAddEquiv.{0} L X (unitModule X L) n

private theorem fieldScalar_forget (c : L) :
    (SheafOfModules.toSheaf (largeCoefficientRing X L)).map
      (continuousCoefficientModuleScalarEnd L X c (unitModule X L)) = continuousFieldScalar X L c := by
  ext V m
  rfl

private theorem fieldForget_scale (c : L) (x : nativeUnitH X L n) :
    fieldForgetAddEquiv X L n (c • x) = c • fieldForgetAddEquiv X L n x := by
  let M := unitModule X L
  let H := largeCoefficientGlobalCohomology L X n
  let f := continuousCoefficientModuleScalarEnd L X c M
  have hs : H.map f x = c • x :=
    ConcreteCategory.congr_hom (continuousCoefficientGlobalCohomologyScalar L X c M n) x
  have hf := @fieldCoefficientGlobalCohomologyForgetAddEquiv_naturality.{0} L
    inferInstance inferInstance inferInstance inferInstance X M M f n x
  have h : fieldForgetAddEquiv X L n (H.map f x) =
      Sheaf.H.map ((SheafOfModules.toSheaf (largeCoefficientRing X L)).map f) n
        (fieldForgetAddEquiv X L n x) := hf
  rw [hs] at h
  exact h.trans (congrArg (fun q => Sheaf.H.map q n (fieldForgetAddEquiv X L n x))
    (fieldScalar_forget X L c))

/-- The underlying-sheaf comparison respects the original target scalar. -/
def continuousFieldUnitModuleCohomologyEquiv :
    nativeUnitH X L n ≃ₗ[L] ContinuousFieldCohomology X L n :=
  AddEquiv.toLinearEquiv (fieldForgetAddEquiv X L n) (fieldForget_scale X L n)

end Katz.FiniteCoefficients
