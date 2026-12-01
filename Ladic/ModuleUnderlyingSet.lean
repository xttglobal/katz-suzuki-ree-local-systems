/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IntegralSheaf
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u v
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable {C : Type (max u v)} [Category.{v} C] {J : GrothendieckTopology C}

/-- The underlying sheaf of sets of a sheaf of modules. -/
noncomputable def moduleUnderlyingSet (R : Sheaf J RingCat.{max u v}) :
    SheafOfModules.{max u v} R ⥤ Sheaf J (Type (max u v)) :=
  SheafOfModules.toSheaf R ⋙ sheafCompose J (forget AddCommGrpCat.{max u v})

/-- Forgetting the module operations preserves finite limits of sheaves. -/
noncomputable instance moduleUnderlyingSet_preservesFiniteLimits (R : Sheaf J RingCat.{max u v}) :
    PreservesFiniteLimits (moduleUnderlyingSet R) := by
  let W := (Functor.whiskeringRight Cᵒᵖ AddCommGrpCat.{max u v} (Type (max u v))).obj
    (forget AddCommGrpCat.{max u v})
  haveI : PreservesFiniteLimits W := ⟨fun _ _ _ => inferInstance⟩
  haveI : PreservesFiniteLimits
      (moduleUnderlyingSet R ⋙ sheafToPresheaf J (Type (max u v))) :=
    inferInstanceAs (PreservesFiniteLimits
      ((SheafOfModules.toSheaf R ⋙ sheafToPresheaf J AddCommGrpCat.{max u v}) ⋙ W))
  exact preservesFiniteLimits_of_reflects_of_preserves _ (sheafToPresheaf J (Type (max u v)))

/-- The underlying set sheaf of the unit is the underlying coefficient sheaf. -/
noncomputable def moduleUnitUnderlyingSetIso (R : Sheaf J RingCat.{max u v}) :
    (moduleUnderlyingSet R).obj (SheafOfModules.unit R) ≅
      (sheafCompose J (forget RingCat.{max u v})).obj R := Iso.refl _

/-- Finite free modules have the corresponding finite product of underlying sets. -/
noncomputable def finiteFreeUnderlyingSetIso (R : Sheaf J RingCat.{max u v}) (r : ℕ) :
    (moduleUnderlyingSet R).obj (finiteFree R r) ≅
      ∏ᶜ fun _ : Fin r => (sheafCompose J (forget RingCat.{max u v})).obj R :=
  PreservesProduct.iso (moduleUnderlyingSet R) (fun _ : Fin r => SheafOfModules.unit R) ≪≫
    Pi.mapIso (fun _ => moduleUnitUnderlyingSetIso R)

end Ladic
