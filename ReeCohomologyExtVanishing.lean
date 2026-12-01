/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ExtExactFunctorCompositionHigher
import Ladic.ProetaleAbInverseImageCoherence
import Ladic.ProetaleCohomologyPullback

/-! Transport of vanishing along natural isomorphisms of exact inverse
image functors. This applies to Yoneda classes in all degrees. -/
noncomputable section
namespace Katz.FiniteCoefficients
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry AlgebraicGeometry.Scheme Ladic Opposite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits
universe u v w
section
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {A B D : C}
theorem preIso_ext_zero_iff (f : A ⟶ B) [IsIso f] (n : ℕ) (x : Ext.{w} B D n) :
    (Ext.mk₀ f).comp x (zero_add n) = 0 ↔ x = 0 := by
  let g := ((extFunctor (C := C) n).map f.op).app D
  change g x = 0 ↔ x = 0
  exact ⟨fun h => (ConcreteCategory.bijective_of_isIso g).injective (h.trans g.hom.map_zero.symm),fun h => h ▸ g.hom.map_zero⟩

theorem postIso_ext_zero_iff (f : B ⟶ D) [IsIso f] (n : ℕ) (x : Ext.{w} A B n) :
    x.comp (Ext.mk₀ f) (add_zero n) = 0 ↔ x = 0 := by
  let g := (extFunctorObj (C := C) A n).map f
  change g x = 0 ↔ x = 0
  exact ⟨fun h => (ConcreteCategory.bijective_of_isIso g).injective (h.trans g.hom.map_zero.symm),fun h => h ▸ g.hom.map_zero⟩
end

variable {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
local notation "I" => proetaleAbInverseImage
theorem mapExact_inverseImage_comp_zero_iff {A B : Sheaf (ProEt.topology Z) Ab.{1}} (n : ℕ) (x : Ext.{1} A B n) :
    (x.mapExactFunctor (I (f ≫ g)) : Ext.{1} _ _ n) = 0 ↔
    ((x.mapExactFunctor (I g) : Ext.{1} _ _ n).mapExactFunctor (I f) : Ext.{1} _ _ n) = 0 := by
  let e := proetaleAbInverseImageCompIso f g
  have h := ext_mapExactFunctor_higher_naturality (I g ⋙ I f) (I (f ≫ g)) e.hom n x
  rw [← ext_mapExactFunctor_compFunctor (I g) (I f) n x]
  rw [← preIso_ext_zero_iff (e.hom.app A) n, ← h,postIso_ext_zero_iff]

end Katz.FiniteCoefficients
