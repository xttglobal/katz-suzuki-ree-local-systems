/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ModuleUnitTerminalSections
import Ladic.CoefficientGlobalSections
import Ladic.ExtInjectiveResolutionComparison
import Ladic.RightDerivedExactPostcomp
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt

/-! The continuous coefficient unit represents global sections. Its Ext
groups compute the module-valued RΓ after forgetting scalars, using
injective Hom complexes and exact forgetting. -/

noncomputable section
namespace Ladic
open CategoryTheory Limits CategoryTheory.Abelian Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (L : Type u) [CommRing L] [TopologicalSpace L] [IsTopologicalRing L]
  (X : Scheme.{u})

def coefficientModuleUnitCoyonedaSectionsNatIso :
    preadditiveCoyoneda.obj (op (SheafOfModules.unit (largeCoefficientRing X L))) ≅
      largeCoefficientGlobalSections L X ⋙ forget₂ (ModuleCat.{u+1} L) Ab.{u+1} :=
  NatIso.ofComponents (fun M =>
    (moduleUnitTerminalHomAddEquiv (proetaleIdentityIsTerminal X) M).toAddCommGrpIso) (by
      intro M N f
      ext g
      exact moduleUnitTerminalHomAddEquiv_naturality (proetaleIdentityIsTerminal X) g f)

def coefficientModuleUnitExtCohomologyAddEquiv
    (M : SheafOfModules.{u+1} (largeCoefficientRing X L)) (degree : ℕ) :
    Ext.{u+1} (SheafOfModules.unit (largeCoefficientRing X L)) M degree ≃+
      (largeCoefficientGlobalCohomology L X degree).obj M := by
  let Γ := largeCoefficientGlobalSections L X
  let V := forget₂ (ModuleCat.{u+1} L) Ab.{u+1}
  haveI : PreservesLimits V :=
    ModuleCat.forget₂AddCommGroup_preservesLimits.{u+1,u} (R := L)
  haveI : PreservesFiniteColimits V := {
    preservesFiniteColimits := fun J _ _ =>
      ModuleCat.forget₂PreservesColimitsOfShape.{u+1,u,0,0} (R := L) (J := J) }
  haveI : V.PreservesHomology := Functor.preservesHomologyOfExact V
  let a := extRightDerivedCoyonedaAddEquiv
    (SheafOfModules.unit (largeCoefficientRing X L)) M degree
  let e := (rightDerivedNatIso _
    (coefficientModuleUnitCoyonedaSectionsNatIso L X) degree).app M
  let f := (rightDerivedExactPostcompIso Γ V degree).app M
  exact a.trans (e.addCommGroupIsoToAddEquiv.trans f.addCommGroupIsoToAddEquiv)

end Ladic
