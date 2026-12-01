/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.DerivedCoefficientForgetTransport
public import Ladic.CoherentCoefficientPushforwardForgetSectionsSquare
public import Ladic.CoefficientSchemeIsoGlobalCohomology
public import Ladic.TorsionFreeCoefficientGlobalCohomology

/-! Compatibility of the same coefficient-forget comparison with
scheme-isomorphism derived direct image. Exactness, injective preservation
and the ordinary square are proved. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
variable (L : Type u) [CommRing L] [Module.IsTorsionFree ℤ L]
  [TopologicalSpace L] [IsTopologicalRing L] {X Y : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem coefficientSchemeIsoForgetDerived_square
    (e : X ≅ Y) (M : SheafOfModules.{u+1} (largeCoefficientRing X L)) (n : ℕ) :
    (forget₂ (ModuleCat.{u+1} L) Ab.{u+1}).map
        ((coefficientPushforwardGlobalCohomologyIso L e.hom n).hom.app M) ≫
      (torsionFreeGlobalCohomologyForgetDerivedIso L X n).hom.app M =
    (torsionFreeGlobalCohomologyForgetDerivedIso L Y n).hom.app
        ((largeCoefficientPushforward L e.hom).obj M) ≫
      (((sheafSections (ProEt.topology Y) Ab.{u+1}).obj
        (op (ProEt.mk (𝟙 Y)))).rightDerived n).map
        ((largeCoefficientPushforwardUnderlyingIso L e.hom).hom.app M) ≫
      (exactPrecompRightDerivedIso (proetaleAbPushforward e.hom)
        ((sheafSections (ProEt.topology Y) Ab.{u+1}).obj
          (op (ProEt.mk (𝟙 Y)))) n).hom.app
        ((SheafOfModules.toSheaf.{u+1} (largeCoefficientRing X L)).obj M) ≫
      ((proetaleAbPushforwardGlobalSectionsIso e.hom).hom.rightDerived n).app
        ((SheafOfModules.toSheaf.{u+1} (largeCoefficientRing X L)).obj M) := by
  let P := largeCoefficientPushforward L e.hom
  let Q := proetaleAbPushforward e.hom
  let U := SheafOfModules.toSheaf.{u+1} (largeCoefficientRing X L)
  let W := SheafOfModules.toSheaf.{u+1} (largeCoefficientRing Y L)
  let G := largeCoefficientGlobalSections L X
  let H := largeCoefficientGlobalSections L Y
  let S := (sheafSections (ProEt.topology X) Ab.{u+1}).obj (op (ProEt.mk (𝟙 X)))
  let T := (sheafSections (ProEt.topology Y) Ab.{u+1}).obj (op (ProEt.mk (𝟙 Y)))
  let V : ModuleCat.{u+1} L ⥤ Ab.{u+1} := forget₂ (ModuleCat.{u+1} L) Ab.{u+1}
  letI : U.PreservesInjectiveObjects :=
    torsionFreeLargeCoefficientToSheaf_preservesInjectives X L
  letI : W.PreservesInjectiveObjects :=
    torsionFreeLargeCoefficientToSheaf_preservesInjectives Y L
  letI : PreservesLimits V :=
    ModuleCat.forget₂AddCommGroup_preservesLimits.{u+1,u} (R := L)
  letI : PreservesFiniteColimits V := {
    preservesFiniteColimits := fun J _ _ =>
      ModuleCat.forget₂PreservesColimitsOfShape.{u+1,u,0,0} (R := L) (J := J) }
  letI : V.PreservesHomology := Functor.preservesHomologyOfExact V
  have h := derivedCoefficientForgetComparison_transport P Q U W G H S T V
    (largeCoefficientGlobalSectionsForgetIso L X)
    (largeCoefficientGlobalSectionsForgetIso L Y)
    (largeCoefficientPushforwardUnderlyingIso L e.hom)
    (largeCoefficientPushforwardGlobalSectionsIso L e.hom)
    (proetaleAbPushforwardGlobalSectionsIso e.hom)
    (coefficientPushforwardForgetSections_square L e.hom) n M
  exact h

end Ladic
