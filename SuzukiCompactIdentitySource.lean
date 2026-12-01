/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiOuterLocalization
import Ladic.CoefficientPullbackIdentity

/-! Pullback by the identity pair acts identically on compact cohomology.
The sheaf calculation uses the monic extension-by-zero counit. The
derived calculation evaluates the comparison on a resolution. -/
noncomputable section
namespace Suzuki.CompactIdentityProof
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic
open Katz.GaussChartSpecialization
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

private theorem derivedIdentity {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasInjectiveResolutions C] (P : C ⥤ C) [P.Additive] [P.PreservesHomology]
    [P.PreservesInjectiveObjects] (G : C ⥤ D) [G.Additive] (η : 𝟭 C ⟶ P)
    (ζ : P ⋙ G ≅ G) (cancels : ∀ M, G.map (η.app M) ≫ ζ.hom.app M = 𝟙 _)
    (M : C) (n : ℕ) :
    (G.rightDerived n).map (η.app M) ≫ (exactPrecompRightDerivedIso P G n).hom.app M ≫
      (ζ.hom.rightDerived n).app M = 𝟙 _ := by
  let I := injectiveResolution M
  let J := mapInjectiveResolution P I
  let φ : I.cocomplex ⟶ J.cocomplex :=
    { f := fun i => η.app (I.cocomplex.X i)
      comm' := fun i j _ => (η.naturality (I.cocomplex.d i j)).symm }
  have hφ : I.ι.f 0 ≫ φ.f 0 = η.app M ≫ J.ι.f 0 := by
    simpa only [J, φ, mapInjectiveResolution_ι_f_zero, Functor.id_map] using
      η.naturality (show M ⟶ I.cocomplex.X 0 from I.ι.f 0)
  let H := HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n
  let ψ := (NatTrans.mapHomologicalComplex ζ.hom _).app I.cocomplex
  have hψ : (G.mapHomologicalComplex _).map φ ≫ ψ = 𝟙 _ := by
    ext i
    exact cancels _
  change (G.rightDerived n).map (η.app M) ≫
    ((J.isoRightDerivedObj G n).hom ≫ (I.isoRightDerivedObj (P ⋙ G) n).inv) ≫ _ = _
  rw [I.rightDerived_app_eq ζ.hom n]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, I.isoRightDerivedObj_hom_naturality (η.app M) J φ hφ G n]
  change ((I.isoRightDerivedObj G n).hom ≫ H.map ((G.mapHomologicalComplex _).map φ)) ≫
    H.map ψ ≫ (I.isoRightDerivedObj G n).inv = _
  rw [Category.assoc, ← H.map_comp_assoc, hψ, H.map_id, Category.id_comp, Iso.hom_inv_id]
  rfl

variable (E : Type) [Field E] [TopologicalSpace E] [IsTopologicalRing E]
private theorem unitForwardIdentity (P : Scheme.{0}) :
    largeCoefficientUnitForward E (𝟙 P) =
    (largeCoefficientPushforwardIdentityIso P E).inv.app (SheafOfModules.unit (largeCoefficientRing P E)) := by
  ext U
  rfl

private theorem sectionsIdentity (P : Scheme.{0}) (M : SheafOfModules.{1} (largeCoefficientRing P E)) :
    (largeCoefficientGlobalSections E P).map ((largeCoefficientPushforwardIdentityIso P E).inv.app M) ≫
      (largeCoefficientPushforwardGlobalSectionsIso E (𝟙 P)).hom.app M = 𝟙 _ := by
  ext x
  let U := AlgebraicGeometry.Scheme.ProEt.mk (𝟙 P)
  let V := (proetaleBaseChange (𝟙 P)).obj U
  let a := (proetaleBaseChangeIdentityIso P).hom.app U
  let b : U ⟶ V := ((IsTerminal.isTerminalObj (proetaleBaseChange (𝟙 P)) U
    (proetaleIdentityIsTerminal P)).uniqueUpToIso (proetaleIdentityIsTerminal P)).inv
  change M.val.presheaf.map b.op (M.val.presheaf.map a.op x) = x
  rw [← Functor.map_comp_apply, ← op_comp]
  rw [show b ≫ a = 𝟙 U from (proetaleIdentityIsTerminal P).hom_ext _ _]
  simp

theorem compactIdentity : CompactIdentity E := by
  intro U P j _
  let M := SheafOfModules.unit (largeCoefficientRing P E)
  let c := (largeCoefficientOpenExtensionAdjunction E j).counit.app M
  let I := largeCoefficientPushforwardIdentityIso P E
  let D := largeCoefficientPushforward E (𝟙 P)
  letI : D.PreservesHomology := largeCoefficientSchemeIsoPushforward_preservesHomology E (Iso.refl P)
  letI : D.PreservesInjectiveObjects := largeCoefficientSchemeIsoPushforward_preservesInjectiveObjects E (Iso.refl P)
  let a : CompactPairAut j := ⟨Iso.refl _, Iso.refl _, by simp⟩
  let f := coefficientOpenNativeRestrictedForward E j a.affine a.proper a.square M
    (largeCoefficientUnitForward E (𝟙 P))
  have lift : f = I.inv.app _ := by
    apply (cancel_mono (D.map c)).mp
    exact (coefficientOpenNativeRestrictedForward_counit E j a.affine a.proper a.square M
      (largeCoefficientUnitForward E (𝟙 P))).trans (by rw [unitForwardIdentity]; exact I.inv.naturality c)
  have h := derivedIdentity D (largeCoefficientGlobalSections E P) I.inv
    (largeCoefficientPushforwardGlobalSectionsIso E (𝟙 P)) (sectionsIdentity E P)
    ((largeCoefficientOpenExtension E j).obj ((largeCoefficientOpenRestriction E j).obj M)) 1
  change ((largeCoefficientGlobalCohomology E P 1).map f ≫
    (coefficientPushforwardGlobalCohomologyIso E (𝟙 P) 1).hom.app _).hom = _
  rw [lift]
  exact congrArg ModuleCat.Hom.hom h

end Suzuki.CompactIdentityProof
