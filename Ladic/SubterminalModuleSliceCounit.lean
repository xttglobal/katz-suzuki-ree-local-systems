/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.RingedSiteAdjunctionCounitIso
public import Mathlib.CategoryTheory.Subterminal
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-! For a subterminal site object, restriction followed by its right
adjoint has invertible counit. This is proved on the exact counit, by
its section formula and the slice-unit isomorphism. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits
universe u v w z
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Type u} [Category.{v} C] [HasBinaryProducts C]
  {J : GrothendieckTopology C} (R : Sheaf J RingCat.{w})
  (x : C) (hx : IsSubterminal x)

def subterminalOverForgetFull : (Over.forget x).Full where
  map_surjective {A B} f := ⟨Over.homMk f (hx (f ≫ B.hom) A.hom), rfl⟩

include hx in
theorem subterminalModuleSlice_counit_isIso
    (M : SheafOfModules.{z} (R.over x)) :
    IsIso ((SheafOfModules.overPushforwardOverAdj (R := R) x).counit.app M) := by
  letI : (Over.forget x).Full := subterminalOverForgetFull x hx
  haveI : IsIso (Over.forgetAdjStar x).unit := inferInstance
  unfold SheafOfModules.overPushforwardOverAdj
  exact ringedSiteAdjunction_counit_isIso (Over.forgetAdjStar x)
    (𝟙 (R.over x)) (SheafOfModules.pushforwardOver (R := R) x) _ _ M

end Ladic
