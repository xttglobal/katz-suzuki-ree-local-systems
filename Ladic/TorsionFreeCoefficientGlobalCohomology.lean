/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.TorsionFreeCoefficientAbInjectives
public import Ladic.CoefficientGlobalCohomologyForget

/-! Derived global sections for continuous integral coefficients. The
comparison uses proved section flatness and native injective resolutions. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

section Derived
variable (L : Type u) [CommRing L] [Module.IsTorsionFree ℤ L]
  [TopologicalSpace L] [IsTopologicalRing L] (X : Scheme.{u})

attribute [local irreducible] exactPrecompRightDerivedIso rightDerivedExactPostcompIso
  rightDerivedNatIso largeCoefficientGlobalSectionsForgetIso

/-- The module-valued derived global sections agree, after forgetting scalars,
with derived terminal evaluation on abelian sheaves. The underlying-sheaf
functor preserves injectives by the proved integer flatness of the
integer-torsion-free continuous coefficient rings. -/
def torsionFreeGlobalCohomologyForgetDerivedIso (n : ℕ) :
    largeCoefficientGlobalCohomology L X n ⋙ forget₂ (ModuleCat.{u + 1} L) Ab.{u + 1} ≅
      SheafOfModules.toSheaf.{u + 1} (largeCoefficientRing X L) ⋙
        ((sheafSections (ProEt.topology X) Ab.{u + 1}).obj
          (op (ProEt.mk (𝟙 X)))).rightDerived n := by
  let U : SheafOfModules.{u + 1} (largeCoefficientRing X L) ⥤
      Sheaf (ProEt.topology X) Ab.{u + 1} :=
    SheafOfModules.toSheaf.{u + 1} (largeCoefficientRing X L)
  let V : ModuleCat.{u + 1} L ⥤ Ab.{u + 1} :=
    forget₂ (ModuleCat.{u + 1} L) Ab.{u + 1}
  let Γ : Sheaf (ProEt.topology X) Ab.{u + 1} ⥤ Ab.{u + 1} :=
    (sheafSections (ProEt.topology X) Ab.{u + 1}).obj
      (op (ProEt.mk (𝟙 X)))
  haveI : U.PreservesInjectiveObjects :=
    torsionFreeLargeCoefficientToSheaf_preservesInjectives X L
  haveI : U.PreservesHomology := by
    change (SheafOfModules.toSheaf.{u + 1} (largeCoefficientRing X L)).PreservesHomology
    infer_instance
  haveI : PreservesLimits V :=
    ModuleCat.forget₂AddCommGroup_preservesLimits.{u + 1, u} (R := L)
  haveI : PreservesFiniteColimits V := {
    preservesFiniteColimits := fun J _ _ =>
      ModuleCat.forget₂PreservesColimitsOfShape.{u + 1, u, 0, 0} (R := L) (J := J) }
  haveI : V.PreservesHomology := by
    change (forget₂ (ModuleCat.{u + 1} L) Ab.{u + 1}).PreservesHomology
    exact Functor.preservesHomologyOfExact V
  exact (rightDerivedExactPostcompIso (largeCoefficientGlobalSections L X) V n).symm ≪≫
    rightDerivedNatIso _ (largeCoefficientGlobalSectionsForgetIso L X) n ≪≫
    (exactPrecompRightDerivedIso U Γ n).symm

attribute [local irreducible] torsionFreeGlobalCohomologyForgetDerivedIso
  proetaleSheafCohomologySectionsObjIso

/-- In every degree, coefficient-module derived global sections have the
same underlying abelian group as Mathlib's Ext-defined pro-etale sheaf
cohomology. There are no assumed comparison or injectivity hypotheses. -/
def torsionFreeGlobalCohomologyForgetObjIso
    (M : SheafOfModules.{u + 1} (largeCoefficientRing X L)) (n : ℕ) :
    (forget₂ (ModuleCat.{u + 1} L) Ab.{u + 1}).obj
      ((largeCoefficientGlobalCohomology L X n).obj M) ≅
        (Sheaf.functorH.{u + 1, u + 1} (ProEt.topology X) n).obj
          ((SheafOfModules.toSheaf.{u + 1} (largeCoefficientRing X L)).obj M) :=
  (torsionFreeGlobalCohomologyForgetDerivedIso L X n).app M ≪≫
    (proetaleSheafCohomologySectionsObjIso X
      ((SheafOfModules.toSheaf.{u + 1} (largeCoefficientRing X L)).obj M) n).symm

/-- The comparison as an additive equivalence with the `H`. -/
def torsionFreeGlobalCohomologyForgetAddEquiv
    (M : SheafOfModules.{u + 1} (largeCoefficientRing X L)) (n : ℕ) :
    (largeCoefficientGlobalCohomology L X n).obj M ≃+
      ((SheafOfModules.toSheaf.{u + 1} (largeCoefficientRing X L)).obj M).H n :=
  (torsionFreeGlobalCohomologyForgetObjIso L X M n).addCommGroupIsoToAddEquiv

end Derived
end Ladic
