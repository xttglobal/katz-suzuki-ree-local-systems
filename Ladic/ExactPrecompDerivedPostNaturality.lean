/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ExactPrecompDerivedResolution

/-! Exact precomposition is natural in the functor being derived,
computed on the same mapped injective resolution. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E]
  [HasInjectiveResolutions C] [HasInjectiveResolutions D]
  (F : C ⥤ D) [F.Additive] [F.PreservesHomology] [F.PreservesInjectiveObjects]
  (G G' : D ⥤ E) [G.Additive] [G'.Additive]

theorem exactPrecompRightDerivedIso_naturality_post
    (α : G ⟶ G') (degree : ℕ) (X : C) :
    (α.rightDerived degree).app (F.obj X) ≫
        (exactPrecompRightDerivedIso F G' degree).hom.app X =
      (exactPrecompRightDerivedIso F G degree).hom.app X ≫
        ((Functor.whiskerLeft F α).rightDerived degree).app X := by
  let I := injectiveResolution X
  rw [exactPrecompRightDerivedIso_hom_app_resolution F G I,
    exactPrecompRightDerivedIso_hom_app_resolution F G' I,
    InjectiveResolution.rightDerived_app_eq α (mapInjectiveResolution F I),
    InjectiveResolution.rightDerived_app_eq (Functor.whiskerLeft F α) I]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rfl

end Ladic
