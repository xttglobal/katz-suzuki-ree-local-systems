/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ModuleUnderlyingSet
public import Ladic.CounitHomDescent

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
universe u v
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable {C : Type (max u v)} [Category.{v} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{max u v}}

/-- Evaluate an underlying set-sheaf map with its module section types exposed. -/
noncomputable def moduleUnderlyingMapApp {M N : SheafOfModules.{max u v} R}
    (f : (moduleUnderlyingSet R).obj M ⟶ (moduleUnderlyingSet R).obj N) (V : Cᵒᵖ) :
    M.val.obj V → N.val.obj V := fun x => f.hom.app V x

/-- Addition as a morphism of the underlying set sheaves. -/
noncomputable def moduleUnderlyingAdd (M : SheafOfModules.{max u v} R) :
    (moduleUnderlyingSet R).obj M ⊗ (moduleUnderlyingSet R).obj M ⟶
      (moduleUnderlyingSet R).obj M where
  hom := {
    app V := ↾fun (p : M.val.obj V × M.val.obj V) => p.1 + p.2
    naturality := by
      intro V W f
      ext p
      change M.val.obj V × M.val.obj V at p
      exact ((M.val.map f).hom.map_add p.1 p.2).symm }

/-- Scalar multiplication as a morphism of underlying set sheaves. -/
noncomputable def moduleUnderlyingSmul (M : SheafOfModules.{max u v} R) :
    (sheafCompose J (forget RingCat.{max u v})).obj R ⊗
      (moduleUnderlyingSet R).obj M ⟶ (moduleUnderlyingSet R).obj M where
  hom := {
    app V := ↾fun (p : R.obj.obj V × M.val.obj V) => p.1 • p.2
    naturality := by
      intro V W f
      ext p
      exact (M.val.map_smul f p.1 p.2).symm }

/-- A map of underlying set sheaves commuting with addition and scalar multiplication
is a morphism of module sheaves. -/
noncomputable def moduleHomOfUnderlying
    {M N : SheafOfModules.{max u v} R}
    (f : (moduleUnderlyingSet R).obj M ⟶ (moduleUnderlyingSet R).obj N)
    (ha : moduleUnderlyingAdd M ≫ f = (f ⊗ₘ f) ≫ moduleUnderlyingAdd N)
    (hs : moduleUnderlyingSmul M ≫ f = (𝟙 _ ⊗ₘ f) ≫ moduleUnderlyingSmul N) : M ⟶ N where
  val := {
    app V := ModuleCat.ofHom {
      toFun := fun x => f.hom.app V x
      map_add' := fun x y => congrArg (fun g => g.hom.app V (x, y)) ha
      map_smul' := fun r x => congrArg (fun g => g.hom.app V (r, x)) hs }
    naturality := by
      intro V W g
      ext x
      exact congrArg (fun t => t x) (f.hom.naturality g) }

end Ladic
