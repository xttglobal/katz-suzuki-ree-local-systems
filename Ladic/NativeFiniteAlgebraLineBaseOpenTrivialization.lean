/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeFiniteAlgebraLineBaseOpenFrame
import Ladic.NativeGeometricPicardPullback
import Ladic.AffineNativePicardClassification
import Ladic.TildeAffinePullback
import Ladic.ScalarExtensionTensorComparison

/-! The base-open algebraic frame gives a line trivialization after the
localization Spec map. Affine algebraization, original scheme-module
pullback and the localized module/tensor comparison are all retained. -/
noncomputable section
namespace Ladic
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] nativeLineOverWeakSheafify nativeLineOverLocallyBijective
universe u
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
  [hFinite : Module.Finite R S]
include hFinite

theorem nativeFiniteAlgebraLine_baseOpenTrivialization
    (L : NativeGeometricLine (Spec (CommRingCat.of S))) (p : Ideal R) [p.IsPrime] :
    ∃ a ∉ p, Nonempty (
      (nativeGeometricLinePullback
        (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (algebraMap R S a))))) L).val ≅
      SheafOfModules.unit
        (Spec (CommRingCat.of (Localization.Away (algebraMap R S a)))).ringCatSheaf) := by
  obtain ⟨q, hq, hI⟩ := L.property
  obtain ⟨P, ⟨eP⟩, _⟩ := nativeAffineLine_existsUnique_picard S L.val q hq hI
  obtain ⟨a, ha, hfree⟩ := nativeFiniteAlgebraLine_baseOpenFrame R S P p
  let T := Submonoid.powers (algebraMap R S a)
  let A := Localization.Away (algebraMap R S a)
  let α : CommRingCat.of S ⟶ CommRingCat.of A := CommRingCat.ofHom (algebraMap S A)
  letI : Module.Free A (LocalizedModule T P) := hfree
  let e : LocalizedModule T P ≃ₗ[A] A :=
    (Module.Invertible.free_iff_linearEquiv.mp (inferInstance : Module.Free A (LocalizedModule T P))).some
  let ebase : A ⊗[S] P ≃ₗ[A] LocalizedModule T P :=
    (IsLocalizedModule.isBaseChange T A (LocalizedModule.mkLinearMap T P)).equiv
  let eM : (ModuleCat.extendScalars α.hom).obj (ModuleCat.of S P) ≅ ModuleCat.of A A :=
    (scalarExtensionTensorIso S A (ModuleCat.of S P)).symm ≪≫
      (ebase ≪≫ₗ e).toModuleIso
  refine ⟨a, ha, ⟨?_⟩⟩
  exact (Scheme.Modules.pullback (Spec.map α)).mapIso eP.symm ≪≫
    tildeAffinePullbackAppIso α (ModuleCat.of S P) ≪≫
    (tilde.functor (CommRingCat.of A)).mapIso eM ≪≫ tildeSelf

end Ladic
