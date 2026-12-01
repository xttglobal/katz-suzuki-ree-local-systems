/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.InverseImageAdjunctionDerivedCoefficientPullback
import Ladic.CoherentCoefficientSchemeIsoForgetDerivedSquare
import Ladic.NativeProetaleOpenInverseImageInjectives
import ReeCohomologyFieldForget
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
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits
attribute [local irreducible] largeCoefficientGlobalCohomology
  largeCoefficientGlobalCohomologyForgetAddEquiv

private theorem nativeFieldForget_sections (X : Scheme.{0})
    (E : Type) [NormedField E] [CharZero E] (n : ℕ)
    (x : (largeCoefficientGlobalCohomology E X n).obj
      (SheafOfModules.unit (largeCoefficientRing X E))) :
    sheafCohomologyRightDerivedSectionsAddEquiv (ProEt.topology X)
      (proetaleIdentityIsTerminal X) (continuousFieldCoefficient X E) n
      (continuousFieldUnitModuleCohomologyEquiv X E n x) =
    (largeCoefficientGlobalCohomologyForgetDerivedIso E X n).hom.app
      (SheafOfModules.unit (largeCoefficientRing X E)) x := by
  let M := SheafOfModules.unit (largeCoefficientRing X E)
  let D := (largeCoefficientGlobalCohomologyForgetDerivedIso E X n).app M
  let A := (SheafOfModules.toSheaf.{1} (largeCoefficientRing X E)).obj M
  let s := proetaleSheafCohomologySectionsObjIso X A n
  have hv : (continuousFieldUnitModuleCohomologyEquiv X E n) x =
      (D.hom ≫ s.inv) x := by
    unfold continuousFieldUnitModuleCohomologyEquiv
    change fieldForgetAddEquiv X E n x = _
    unfold fieldForgetAddEquiv largeCoefficientGlobalCohomologyForgetAddEquiv largeCoefficientGlobalCohomologyForgetObjIso
    rfl
  rw [hv]
  change s.hom (s.inv (D.hom x)) = D.hom x
  exact ConcreteCategory.congr_hom s.inv_hom_id (D.hom x)

/-- The geometric continuous coefficient pullback is computed by derived
direct image of its ordinary continuous coefficient mate. -/
theorem continuousFieldPullback_derivedSections
    {X Y : Scheme.{0}} (e : X ≅ Y)
    (E : Type) [NormedField E] [CharZero E] (n : ℕ)
    (x : ContinuousFieldCohomology Y E n) :
    sheafCohomologyRightDerivedSectionsAddEquiv (ProEt.topology X)
      (proetaleIdentityIsTerminal X) (continuousFieldCoefficient X E) n
      (continuousFieldCohomologyPullback e.hom E n x) =
    (((((sheafSections (ProEt.topology Y) Ab.{1}).obj
          (op (ProEt.mk (𝟙 Y)))).rightDerived n).map
          (continuousCoefficientAbBaseChange e.hom (ULift.{1} E))) ≫
      (exactPrecompRightDerivedIso (proetaleAbPushforward e.hom)
        ((sheafSections (ProEt.topology Y) Ab.{1}).obj
          (op (ProEt.mk (𝟙 Y)))) n).hom.app (continuousFieldCoefficient X E) ≫
      ((proetaleAbPushforwardGlobalSectionsIso e.hom).hom.rightDerived n).app
        (continuousFieldCoefficient X E))
      (sheafCohomologyRightDerivedSectionsAddEquiv (ProEt.topology Y)
        (proetaleIdentityIsTerminal Y) (continuousFieldCoefficient Y E) n x) := by
  let G := proetaleBaseChange e.hom
  let A := continuousFieldCoefficient Y E
  let B := continuousFieldCoefficient X E
  let L := proetaleAbInverseImage e.hom
  let P := proetaleAbPushforward e.hom
  let adj := proetaleAbInverseImageAdjunction e.hom
  let c := continuousFieldCoefficientInverseImageMap e.hom E
  let b := continuousCoefficientAbBaseChange e.hom (ULift.{1} E)
  letI : IsOpenImmersion e.hom := inferInstance
  letI : L.PreservesHomology := Functor.preservesHomologyOfExact L
  letI : L.PreservesInjectiveObjects :=
    nativeOpenAbInverseImage_preservesInjectiveObjects e.hom
  have hc : adj.unit.app A ≫ P.map c = b := by
    have h := (adj.homEquiv A B).apply_symm_apply b
    change (adj.homEquiv A B) c = b at h
    rw [Adjunction.homEquiv_unit] at h
    exact h
  letI : (G.sheafPushforwardContinuous Ab.{1}
      (ProEt.topology Y) (ProEt.topology X)).Additive := {
    map_add := by
      intro M N f g
      ext V z
      rfl }
  letI : (G.sheafPushforwardContinuous Ab.{1}
      (ProEt.topology Y) (ProEt.topology X)).PreservesHomology :=
    proetaleAbSchemeIsoPushforward_preservesHomology e
  letI : (G.sheafPushforwardContinuous Ab.{1}
      (ProEt.topology Y) (ProEt.topology X)).PreservesInjectiveObjects :=
    proetaleAbSchemeIsoPushforward_preservesInjectives e
  have h := inverseImageAdjunctionDerivedCoefficientPullback
    (J := ProEt.topology Y) (K := ProEt.topology X) G
    (proetaleIdentityIsTerminal Y) (proetaleBaseChangeIdentityIsTerminal e.hom)
    (proetaleIdentityIsTerminal X) adj A B c n x
  change sheafCohomologyRightDerivedSectionsAddEquiv (ProEt.topology X)
      (proetaleIdentityIsTerminal X) B n
      (continuousFieldCohomologyPullback e.hom E n x) =
    (((((sheafSections (ProEt.topology Y) Ab.{1}).obj
          (op (ProEt.mk (𝟙 Y)))).rightDerived n).map
          (adj.unit.app A ≫ P.map c)) ≫
      (exactPrecompRightDerivedIso P
        ((sheafSections (ProEt.topology Y) Ab.{1}).obj
          (op (ProEt.mk (𝟙 Y)))) n).hom.app B ≫
      ((proetaleAbPushforwardGlobalSectionsIso e.hom).hom.rightDerived n).app B)
      (sheafCohomologyRightDerivedSectionsAddEquiv (ProEt.topology Y)
        (proetaleIdentityIsTerminal Y) A n x) at h
  rw [hc] at h
  exact h

/-- Exact coefficient direct image, followed by its forgetful
comparison, is the geometric pullback. -/
theorem nativeFieldForward_geometricPullback
    {X : Scheme.{0}} (e : X ≅ X)
    (E : Type) [NormedField E] [CharZero E] (n : ℕ)
    (x : (largeCoefficientGlobalCohomology E X n).obj
      (SheafOfModules.unit (largeCoefficientRing X E))) :
    continuousFieldUnitModuleCohomologyEquiv X E n
      ((coefficientPushforwardGlobalCohomologyIso E e.hom n).hom.app
        (SheafOfModules.unit (largeCoefficientRing X E))
        ((largeCoefficientGlobalCohomology E X n).map
          (largeCoefficientUnitForward E e.hom) x)) =
      continuousFieldCohomologyPullback e.hom E n
        (continuousFieldUnitModuleCohomologyEquiv X E n x) := by
  let M := SheafOfModules.unit (largeCoefficientRing X E)
  let U := SheafOfModules.toSheaf.{1} (largeCoefficientRing X E)
  let u := largeCoefficientUnitForward E e.hom
  let P := proetaleAbPushforward e.hom
  let δ : U.obj ((largeCoefficientPushforward E e.hom).obj M) ⟶
      P.obj (U.obj M) :=
    (largeCoefficientPushforwardUnderlyingIso E e.hom).hom.app M
  let D := largeCoefficientGlobalCohomologyForgetDerivedIso E X n
  let S := (sheafSections (ProEt.topology X) Ab.{1}).obj (op (ProEt.mk (𝟙 X)))
  let C := (coefficientPushforwardGlobalCohomologyIso E e.hom n).hom.app M
  let V := forget₂ (ModuleCat.{1} E) Ab.{1}
  let ζ := proetaleAbPushforwardGlobalSectionsIso e.hom
  have hb : U.map u ≫ δ = continuousCoefficientAbBaseChange e.hom (ULift.{1} E) := by
    ext V z
    rfl
  have hD : torsionFreeGlobalCohomologyForgetDerivedIso E X n = D := rfl
  have hf := coefficientSchemeIsoForgetDerived_square E e M n
  rw [hD] at hf
  let H := largeCoefficientGlobalCohomology E X n
  let A := (exactPrecompRightDerivedIso P S n).hom.app (U.obj M) ≫
        (ζ.hom.rightDerived n).app (U.obj M)
  let N := (largeCoefficientPushforward E e.hom).obj M
  let Γ := S.rightDerived n
  have square : V.map C ≫ D.hom.app M = D.hom.app N ≫ Γ.map δ ≫ A := hf
  have nat : V.map (H.map u) ≫ D.hom.app N = D.hom.app M ≫ Γ.map (U.map u) :=
    D.hom.naturality u
  have comp : V.map (H.map u) ≫ V.map C ≫ D.hom.app M =
      D.hom.app M ≫ Γ.map (continuousCoefficientAbBaseChange e.hom (ULift.{1} E)) ≫ A := by
    rw [square, ← Category.assoc, nat]
    simp only [Category.assoc]
    rw [← Γ.map_comp_assoc, hb]
  have hval := ConcreteCategory.congr_hom comp (show V.obj (H.obj M) from x)
  apply (sheafCohomologyRightDerivedSectionsAddEquiv (ProEt.topology X)
    (proetaleIdentityIsTerminal X) (continuousFieldCoefficient X E) n).injective
  rw [nativeFieldForget_sections]
  rw [continuousFieldPullback_derivedSections, nativeFieldForget_sections]
  exact hval

end Katz.FiniteCoefficients
