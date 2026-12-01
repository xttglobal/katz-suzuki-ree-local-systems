/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.CategoryTheory.Sites.Subsheaf
import Mathlib.CategoryTheory.Sites.LocallyBijective

/-! A section locally in the image of an injective coefficient map has a
global preimage, obtained from the image sheaf. -/
noncomputable section
namespace Ladic
open CategoryTheory
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {F G : Sheaf J (Type w)} (φ : F ⟶ G)

theorem sheafToImage_isIso_of_app_injective
    (hφ : ∀ V, Function.Injective (φ.hom.app V)) : IsIso (Sheaf.toImage φ) := by
  apply (Sheaf.isLocallyBijective_iff_isIso (Sheaf.toImage φ)).mp
  constructor
  · apply (Sheaf.isLocallyInjective_iff_injective (Sheaf.toImage φ)).mpr
    intro V x y hxy
    apply hφ V
    exact congrArg Subtype.val hxy
  · exact inferInstance

def sheafImageSectionLift (hφ : ∀ V, Function.Injective (φ.hom.app V))
    (V : Cᵒᵖ) (x : (Sheaf.image φ).obj.obj V) : F.obj.obj V :=
  letI := sheafToImage_isIso_of_app_injective φ hφ
  (asIso (Sheaf.toImage φ)).inv.hom.app V x

theorem sheafImageSectionLift_map (hφ : ∀ V, Function.Injective (φ.hom.app V))
    (V : Cᵒᵖ) (x : (Sheaf.image φ).obj.obj V) :
    φ.hom.app V (sheafImageSectionLift φ hφ V x) = x.val := by
  letI := sheafToImage_isIso_of_app_injective φ hφ
  let e := asIso (Sheaf.toImage φ)
  have he : e.hom.hom.app V (e.inv.hom.app V x) = x :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg (fun f => f.hom) e.inv_hom_id) V) x
  exact congrArg Subtype.val he

end Ladic
