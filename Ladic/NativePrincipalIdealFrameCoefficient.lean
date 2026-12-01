/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CartierIdealModuleInvertible
public import Ladic.NativeOverUnitEndomorphismCoordinate

/-! The coefficient of the regular-principal ideal frame. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def nativePrincipalIdealOverFrameIso {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.affineOpens) (g : Γ(X, U.1)) (hreg : g ∈ nonZeroDivisors Γ(X, U.1))
    (hI : I.ideal U = Ideal.span {g}) :
    (idealSheafModule I).over U.1 ≅ SheafOfModules.unit (X.ringCatSheaf.over U.1) := by
  let hg : g ∈ I.ideal U := hI.symm ▸ Ideal.mem_span_singleton_self g
  let f := idealSheafModuleLocalFrame I U g hg
  letI : IsIso f := idealSheafModuleLocalFrame_isIso I U g hg hreg hI
  exact (asIso f).symm

theorem nativePrincipalIdealOverFrameCoefficient {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.affineOpens) (g : Γ(X, U.1)) (hreg : g ∈ nonZeroDivisors Γ(X, U.1))
    (hI : I.ideal U = Ideal.span {g}) :
    nativeOverUnitEndomorphismCoefficient U.1
      ((nativePrincipalIdealOverFrameIso I U g hreg hI).inv ≫
        (idealSheafModuleι I).over U.1) = g := by
  let hg : g ∈ I.ideal U := hI.symm ▸ Ideal.mem_span_singleton_self g
  change ((idealSheafModuleLocalFrame I U g hg).val.app
    (op (Over.mk (𝟙 U.1))) (1 : Γ(X, U.1))).val = g
  have h := idealSheafModuleLocalFrame_app I U g hg (Over.mk (𝟙 U.1)) (1 : Γ(X, U.1))
  change ((idealSheafModuleLocalFrame I U g hg).val.app
    (op (Over.mk (𝟙 U.1))) (1 : Γ(X, U.1))).val =
      (1 : Γ(X, U.1)) * X.presheaf.map (𝟙 U.1).op g at h
  have hi := ConcreteCategory.congr_hom (X.presheaf.map_id (op U.1)) g
  change X.presheaf.map (𝟙 U.1).op g = g at hi
  exact h.trans ((congrArg (fun q : Γ(X, U.1) => (1 : Γ(X, U.1)) * q) hi).trans
    (one_mul g))

end Ladic
