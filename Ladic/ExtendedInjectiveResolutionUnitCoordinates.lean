/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.InjectiveResolutionPlusNaturality

/-! The extended injective-resolution augmentation at degree zero is the
original augmentation, with only the single-complex and extension
coordinate isomorphisms. These are the maps already used by the
independent Ext/derived comparison. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits HomologicalComplex CochainComplex
variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
  {Y : C} (I : InjectiveResolution Y)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem extendedResolutionUnit_zero_coordinate :
    (extendedResolutionUnit I).f 0 ≫
        (I.cocomplex.extendXIso ComplexShape.embeddingUpNat
          (i := 0) (i' := (0 : ℤ)) rfl).hom =
      (singleObjXSelf (ComplexShape.up ℤ) 0 Y).hom ≫
        (singleObjXSelf (ComplexShape.up ℕ) 0 Y).inv ≫ I.ι.f 0 := by
  dsimp only [extendedResolutionUnit]
  rw [HomologicalComplex.comp_f, extendSingleIso_inv_f,
    extendMap_f I.ι ComplexShape.embeddingUpNat (i := 0) (i' := (0 : ℤ)) rfl]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id]

end Ladic
