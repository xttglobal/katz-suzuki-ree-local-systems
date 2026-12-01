/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.ConcreteCategory.Basic

/-! A natural isomorphism from module-valued objects to abelian groups
induces additive equivalences with its own natural components. The
naturality square proves pointwise naturality without normalizing an
object comparison. -/

noncomputable section
namespace Ladic
open CategoryTheory
universe u w
variable {L : Type u} [Ring L] {C : Type*} [Category* C]
  (F : C ⥤ ModuleCat.{w} L) (H : C ⥤ Ab.{w})
  (η : F ⋙ forget₂ (ModuleCat.{w} L) Ab.{w} ≅ H)

def moduleForgetNatIsoAddEquiv (M : C) : F.obj M ≃+ H.obj M :=
  (η.app M).addCommGroupIsoToAddEquiv

theorem moduleForgetNatIsoAddEquiv_naturality {M N : C} (f : M ⟶ N)
    (x : F.obj M) :
    moduleForgetNatIsoAddEquiv F H η N (F.map f x) =
      H.map f (moduleForgetNatIsoAddEquiv F H η M x) := by
  exact ConcreteCategory.congr_hom (η.hom.naturality f) x

end Ladic
