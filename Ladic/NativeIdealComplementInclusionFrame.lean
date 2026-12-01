/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.IdealSheafModule
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

/-! The ideal inclusion is itself a unit frame away from the closed
subscheme support. Its homomorphism is the inclusion, so the
inverse-line pairing keeps the same rational coefficient. -/
noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme.{u}} (D : X.IdealSheafData)

theorem nativeIdealComplement_preimage_empty (V : Over D.support.compl) :
    D.subschemeι ⁻¹ᵁ V.left = ⊥ := by
  apply SetLike.ext
  intro x
  change (D.subschemeι x ∈ V.left) ↔ False
  constructor
  · intro hx
    have hm : D.subschemeι x ∈ (D.support : Set X) := by
      rw [← D.range_subschemeι]
      exact ⟨x, rfl⟩
    have hn := (leOfHom V.hom) hx
    change D.subschemeι x ∉ (D.support : Set X) at hn
    exact hn hm
  · exact False.elim

def nativeIdealComplementSectionLinearEquiv (V : Over D.support.compl) :
    Γ(idealSheafModule D, V.left) ≃ₗ[Γ(X, V.left)] Γ(X, V.left) where
  toFun s := s.val
  invFun r := ⟨r, by
    change (D.subschemeι.app V.left).hom r = 0
    letI : Subsingleton Γ(D.subscheme, D.subschemeι ⁻¹ᵁ V.left) :=
      CommRingCat.subsingleton_of_isTerminal
        (D.subscheme.sheaf.isTerminalOfEqEmpty (nativeIdealComplement_preimage_empty D V))
    exact Subsingleton.elim _ _⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def nativeIdealComplementInclusionInverse :
    SheafOfModules.unit (X.ringCatSheaf.over D.support.compl) ⟶
      (idealSheafModule D).over D.support.compl where
  val :=
    { app := fun V => ModuleCat.ofHom
        (nativeIdealComplementSectionLinearEquiv D V.unop).symm.toLinearMap
      naturality := fun {V W} f => by
        ext r
        apply Subtype.ext
        rfl }

def nativeIdealComplementInclusionFrame :
    (idealSheafModule D).over D.support.compl ≅
      SheafOfModules.unit (X.ringCatSheaf.over D.support.compl) := by
  exact
    { hom := (idealSheafModuleι D).over D.support.compl
      inv := nativeIdealComplementInclusionInverse D
      hom_inv_id := by
        apply SheafOfModules.hom_ext
        apply PresheafOfModules.hom_ext
        intro V
        ext r
        apply Subtype.ext
        rfl
      inv_hom_id := by
        apply SheafOfModules.hom_ext
        apply PresheafOfModules.hom_ext
        intro V
        ext r
        rfl }

theorem nativeIdealComplementInclusionFrame_hom :
    (nativeIdealComplementInclusionFrame D).hom =
      (idealSheafModuleι D).over D.support.compl := rfl

end Ladic
