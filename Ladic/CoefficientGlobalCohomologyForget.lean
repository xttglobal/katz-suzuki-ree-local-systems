/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientAbInjectives
public import Ladic.ProetaleSheafCohomologySections
public import Ladic.ModuleSheafExact
public import Ladic.InjectiveResolutionMap
public import Ladic.RightDerivedExactPostcomp
public import Mathlib.Algebra.Category.ModuleCat.Colimits

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-! Comparison with ordinary abelian-sheaf cohomology, as in Stacks 03FD.
The argument here uses the stronger injective-preservation statement proved
for the characteristic-zero field coefficient sheaf. That restriction
belongs to this proof, not to the general ring-sheaf comparison in 03FD. -/

section Ordinary
variable (L : Type u) [CommRing L] [TopologicalSpace L] [IsTopologicalRing L]
  (X : Scheme.{u})

/-- Forgetting constant coefficient scalars from global sections is
terminal evaluation of the underlying abelian sheaf. -/
def largeCoefficientGlobalSectionsForgetIso :
    largeCoefficientGlobalSections L X ⋙ forget₂ (ModuleCat.{u + 1} L) Ab.{u + 1} ≅
      SheafOfModules.toSheaf.{u + 1} (largeCoefficientRing X L) ⋙
        (sheafSections (ProEt.topology X) Ab.{u + 1}).obj
          (op (ProEt.mk (𝟙 X))) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro M N f
    rfl)

end Ordinary

section Derived
variable (L : Type u) [Field L] [CharZero L]
  [TopologicalSpace L] [IsTopologicalRing L] (X : Scheme.{u})

attribute [local irreducible] exactPrecompRightDerivedIso rightDerivedExactPostcompIso
  rightDerivedNatIso largeCoefficientGlobalSectionsForgetIso

/-- The module-valued derived global sections agree, after forgetting scalars,
with derived terminal evaluation on abelian sheaves. The underlying-sheaf
functor preserves injectives by the proved integer flatness of the continuous
coefficient rings. -/
def largeCoefficientGlobalCohomologyForgetDerivedIso (n : ℕ) :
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
    largeCoefficientToSheaf_preservesInjectives X L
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

attribute [local irreducible] largeCoefficientGlobalCohomologyForgetDerivedIso
  proetaleSheafCohomologySectionsObjIso

/-- In every degree, coefficient-module derived global sections have the
same underlying abelian group as Mathlib's Ext-defined pro-etale sheaf
cohomology. There are no assumed comparison or injectivity hypotheses. -/
def largeCoefficientGlobalCohomologyForgetObjIso
    (M : SheafOfModules.{u + 1} (largeCoefficientRing X L)) (n : ℕ) :
    (forget₂ (ModuleCat.{u + 1} L) Ab.{u + 1}).obj
      ((largeCoefficientGlobalCohomology L X n).obj M) ≅
        (Sheaf.functorH.{u + 1, u + 1} (ProEt.topology X) n).obj
          ((SheafOfModules.toSheaf.{u + 1} (largeCoefficientRing X L)).obj M) :=
  (largeCoefficientGlobalCohomologyForgetDerivedIso L X n).app M ≪≫
    (proetaleSheafCohomologySectionsObjIso X
      ((SheafOfModules.toSheaf.{u + 1} (largeCoefficientRing X L)).obj M) n).symm

/-- The comparison as an additive equivalence with the `H`. -/
def largeCoefficientGlobalCohomologyForgetAddEquiv
    (M : SheafOfModules.{u + 1} (largeCoefficientRing X L)) (n : ℕ) :
    (largeCoefficientGlobalCohomology L X n).obj M ≃+
      ((SheafOfModules.toSheaf.{u + 1} (largeCoefficientRing X L)).obj M).H n :=
  (largeCoefficientGlobalCohomologyForgetObjIso L X M n).addCommGroupIsoToAddEquiv

end Derived
end Ladic
