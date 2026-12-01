/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.CategoryTheory.Adjunction.Unique

/-! Uniqueness of left adjoints identifies the composite unit with the
target adjunction unit after the given right-adjoint comparison. -/

@[expose] public section
namespace Ladic
open CategoryTheory
universe u₁ u₂ v₁ v₂
variable {A : Type u₁} [Category.{v₁} A]
  {B : Type u₂} [Category.{v₂} B]
  {F H : A ⥤ B} {R T : B ⥤ A}

theorem adjunctionUnit_rightComparison
    (a : F ⊣ R) (e : R ≅ T) (c : H ⊣ T) (M : A) :
    a.unit.app M ≫ e.hom.app (F.obj M) ≫
      T.map ((Adjunction.leftAdjointUniq (a.ofNatIsoRight e) c).hom.app M) =
        c.unit.app M := by
  have h := Adjunction.unit_leftAdjointUniq_hom_app (a.ofNatIsoRight e) c M
  change (a.unit.app M ≫ e.hom.app (F.obj M)) ≫
      T.map ((Adjunction.leftAdjointUniq (a.ofNatIsoRight e) c).hom.app M) =
        c.unit.app M at h
  exact (Category.assoc _ _ _).symm.trans h

end Ladic
