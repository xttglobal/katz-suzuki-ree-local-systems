/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-! Integral multiplication coefficient endomorphisms act by the same
natural-number multiplication on the Ext cohomology. -/
noncomputable section
namespace Ladic
open CategoryTheory Opposite
universe u v w r
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

theorem sheaf_nsmul_identity_app (F : Sheaf J Ab.{w}) (n : ℕ) (V : Cᵒᵖ)
    (a : F.obj.obj V) : (n • (𝟙 F)).hom.app V a = n • a := by
  change (n • (𝟙 (F.obj.obj V))).hom a = n • a
  rfl

theorem sheafH_map_nsmul_identity
    [HasSheafify J Ab.{w}] [HasExt.{r} (Sheaf J Ab.{w})]
    (F : Sheaf J Ab.{w}) (n i : ℕ) (x : Sheaf.H.{r,w} F i) :
    Sheaf.H.map (n • (𝟙 F)) i x = n • x := by
  have h := ConcreteCategory.congr_hom
    ((Sheaf.functorH J i).map_nsmul (f := 𝟙 F) (n := n)) x
  change Sheaf.H.map (n • (𝟙 F)) i x = n • Sheaf.H.map (𝟙 F) i x at h
  exact h.trans (congrArg (fun y => n • y) (Sheaf.H.map_id_apply x))

end Ladic
