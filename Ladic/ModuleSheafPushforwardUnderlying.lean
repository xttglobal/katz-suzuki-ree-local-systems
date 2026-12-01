/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous

/-! The underlying abelian sheaf of module direct image is the abelian
direct image. The ring restriction changes scalars only, so the section
maps coincide before taking derived functors. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits
universe w r
variable {C D : Type*} [Category* C] [Category* D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {G : C ⥤ D} [G.IsContinuous J K]
  {S : Sheaf J RingCat.{r}} {R : Sheaf K RingCat.{r}}
  (φ : S ⟶ (G.sheafPushforwardContinuous RingCat.{r} J K).obj R)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def moduleSheafPushforwardUnderlyingIso :
    SheafOfModules.pushforward.{w} φ ⋙ SheafOfModules.toSheaf.{w} S ≅
      SheafOfModules.toSheaf.{w} R ⋙ G.sheafPushforwardContinuous Ab.{w} J K :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro M N f
    rfl)

end Ladic
