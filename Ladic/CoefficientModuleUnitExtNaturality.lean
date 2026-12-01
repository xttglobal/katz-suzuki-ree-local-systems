/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.CoefficientModuleUnitExtCohomology
import Ladic.ExtRightDerivedTransportNaturality
import Ladic.CoefficientGlobalCohomologyForget
import Ladic.SheafCohomologyRightDerivedSectionsNaturality

/-! Naturality of the original coefficient module-unit Ext comparison
and the original characteristic-zero derived-forget comparison. Their
components remain exactly the comparison maps. -/
noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
section Ring
variable (L : Type u) [CommRing L] [TopologicalSpace L] [IsTopologicalRing L]
  (X : Scheme.{u})

theorem coefficientModuleUnitExtCohomologyAddEquiv_naturality
    {M N : SheafOfModules.{u+1} (largeCoefficientRing X L)} (f : M ⟶ N) (i : ℕ)
    (x : Ext.{u+1} (SheafOfModules.unit (largeCoefficientRing X L)) M i) :
    coefficientModuleUnitExtCohomologyAddEquiv L X N i
        (x.comp (Ext.mk₀ f) (add_zero i)) =
      (largeCoefficientGlobalCohomology L X i).map f
        (coefficientModuleUnitExtCohomologyAddEquiv L X M i x) := by
  let Γ := largeCoefficientGlobalSections L X
  let V := forget₂ (ModuleCat.{u+1} L) Ab.{u+1}
  haveI : PreservesLimits V :=
    ModuleCat.forget₂AddCommGroup_preservesLimits.{u+1,u} (R := L)
  haveI : PreservesFiniteColimits V := {
    preservesFiniteColimits := fun J _ _ =>
      ModuleCat.forget₂PreservesColimitsOfShape.{u+1,u,0,0} (R := L) (J := J) }
  haveI : V.PreservesHomology := Functor.preservesHomologyOfExact V
  let A := SheafOfModules.unit (largeCoefficientRing X L)
  let e := coefficientModuleUnitCoyonedaSectionsNatIso L X
  let η := rightDerivedExactPostcompIso Γ V i
  have h := extRightDerivedTransportAddEquiv_naturality A (Γ ⋙ V) e f i x
  change η.hom.app N
      (((extRightDerivedCoyonedaAddEquiv A N i).trans
        ((rightDerivedNatIso _ e i).app N).addCommGroupIsoToAddEquiv)
        (x.comp (Ext.mk₀ f) (add_zero i))) =
    (largeCoefficientGlobalCohomology L X i).map f
      (η.hom.app M (((extRightDerivedCoyonedaAddEquiv A M i).trans
        ((rightDerivedNatIso _ e i).app M).addCommGroupIsoToAddEquiv) x))
  rw [h]
  exact ConcreteCategory.congr_hom (η.hom.naturality f)
    (((extRightDerivedCoyonedaAddEquiv A M i).trans
      ((rightDerivedNatIso _ e i).app M).addCommGroupIsoToAddEquiv) x)

end Ring
section Field
variable (L : Type u) [Field L] [CharZero L] [TopologicalSpace L] [IsTopologicalRing L]
  (X : Scheme.{u})

def fieldCoefficientGlobalCohomologyForgetNatIso (i : ℕ) :
    largeCoefficientGlobalCohomology L X i ⋙ forget₂ (ModuleCat.{u+1} L) Ab.{u+1} ≅
      SheafOfModules.toSheaf.{u+1} (largeCoefficientRing X L) ⋙
        Sheaf.functorH.{u+1,u+1} (ProEt.topology X) i :=
  largeCoefficientGlobalCohomologyForgetDerivedIso L X i ≪≫
    Functor.isoWhiskerLeft (SheafOfModules.toSheaf.{u+1} (largeCoefficientRing X L))
      (sheafCohomologyRightDerivedSectionsNatIso.{u+1,u}
        (ProEt.topology X) (proetaleIdentityIsTerminal X) i).symm

theorem fieldCoefficientGlobalCohomologyForgetNatIso_app
    (M : SheafOfModules.{u+1} (largeCoefficientRing X L)) (i : ℕ) :
    (fieldCoefficientGlobalCohomologyForgetNatIso L X i).app M =
      largeCoefficientGlobalCohomologyForgetObjIso L X M i := by
  rw [fieldCoefficientGlobalCohomologyForgetNatIso, NatIso.trans_app]
  rfl

theorem fieldCoefficientGlobalCohomologyForgetAddEquiv_naturality
    {M N : SheafOfModules.{u+1} (largeCoefficientRing X L)} (f : M ⟶ N) (i : ℕ)
    (x : (largeCoefficientGlobalCohomology L X i).obj M) :
    largeCoefficientGlobalCohomologyForgetAddEquiv L X N i
        ((largeCoefficientGlobalCohomology L X i).map f x) =
      Sheaf.H.map ((SheafOfModules.toSheaf (largeCoefficientRing X L)).map f) i
        (largeCoefficientGlobalCohomologyForgetAddEquiv L X M i x) := by
  let η := fieldCoefficientGlobalCohomologyForgetNatIso L X i
  have h := ConcreteCategory.congr_hom (η.hom.naturality f) x
  change (η.app N).hom ((largeCoefficientGlobalCohomology L X i).map f x) =
    Sheaf.H.map ((SheafOfModules.toSheaf (largeCoefficientRing X L)).map f) i
      ((η.app M).hom x) at h
  rw [fieldCoefficientGlobalCohomologyForgetNatIso_app,
    fieldCoefficientGlobalCohomologyForgetNatIso_app] at h
  exact h

end Field
end Ladic
