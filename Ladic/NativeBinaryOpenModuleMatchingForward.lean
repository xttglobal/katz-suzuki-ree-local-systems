/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeBinaryOpenModuleMatching

/-! The two chart projection maps of the matching module agree through
the forward overlap Iso. This is the gluing equation used to compute
frame transitions. -/
noncomputable section
namespace Ladic
open CategoryTheory Limits AlgebraicGeometry
variable {X : Scheme} (U V : X.Opens) (M : U.toScheme.Modules) (N : V.toScheme.Modules)
  (e : M.restrict (X.homOfLE (inf_le_left : U ⊓ V ≤ U)) ≅
    N.restrict (X.homOfLE (inf_le_right : U ⊓ V ≤ V)))

 def nativeBinaryOpenModuleMatching_forward_condition := by
  let P : (U ⊓ V).toScheme.Modules ⥤ X.Modules :=
    Scheme.Modules.pushforward (U ⊓ V).ι
  have h := congrArg (fun t => t ≫ P.map e.hom)
    (nativeBinaryOpenModuleMatching_condition U V M N e)
  have hi : P.map e.inv ≫ P.map e.hom = 𝟙 _ :=
    (P.map_comp e.inv e.hom).symm.trans
      ((congrArg P.map e.inv_hom_id).trans (P.map_id _))
  simp only [Category.assoc] at h
  have hr := congrArg (fun t =>
    pullback.snd
      (nativeOpenModuleRestrictionMap U (U ⊓ V) inf_le_left M)
      (nativeOpenModuleRestrictionMap V (U ⊓ V) inf_le_right N ≫
        P.map e.inv) ≫
      nativeOpenModuleRestrictionMap V (U ⊓ V) inf_le_right N ≫ t) hi
  exact h.trans (hr.trans (congrArg
    (fun t => pullback.snd
      (nativeOpenModuleRestrictionMap U (U ⊓ V) inf_le_left M)
      (nativeOpenModuleRestrictionMap V (U ⊓ V) inf_le_right N ≫ P.map e.inv) ≫ t)
    (Category.comp_id (nativeOpenModuleRestrictionMap V (U ⊓ V) inf_le_right N))))

end Ladic
