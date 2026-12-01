/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CompatiblePrimitiveRoots

/-! Compatible cyclic coordinates in the universe of sheaf cohomology.
These use one compatible primitive-root tower. -/

@[expose] public noncomputable section
open CategoryTheory
universe u
namespace Ladic

/-- The cyclic reduction, lifted to the coefficient universe. -/
def liftedZmodPowerReduction (ℓ r : ℕ) :
    AddCommGrpCat.of (ULift.{u + 1} (ZMod (ℓ ^ (r + 1)))) ⟶
      AddCommGrpCat.of (ULift.{u + 1} (ZMod (ℓ ^ r))) :=
  AddCommGrpCat.ofHom {
    toFun a := ULift.up (ZMod.castHom (by rw [pow_succ]; exact dvd_mul_right _ _)
      (ZMod (ℓ ^ r)) a.down)
    map_zero' := congrArg ULift.up (map_zero _)
    map_add' a b := congrArg ULift.up (map_add _ a.down b.down) }

/-- Lift the compatible primitive-root coordinate without changing it. -/
def liftedCompatibleRootCoordinate (K : Type u) [Field K] [IsSepClosed K]
    (ℓ : ℕ) (hℓ : 0 < ℓ) (hunit : IsUnit (ℓ : K)) (r : ℕ) :
    ULift.{u + 1} (ZMod (ℓ ^ r)) ≃+
      ULift.{u + 1} (Additive (rootsOfUnity (ℓ ^ r) K)) where
  toFun a := ULift.up (compatibleRootCoordinate K ℓ hℓ hunit r a.down)
  invFun a := ULift.up ((compatibleRootCoordinate K ℓ hℓ hunit r).symm a.down)
  left_inv a := congrArg ULift.up ((compatibleRootCoordinate K ℓ hℓ hunit r).symm_apply_apply a.down)
  right_inv a := congrArg ULift.up ((compatibleRootCoordinate K ℓ hℓ hunit r).apply_symm_apply a.down)
  map_add' a b := congrArg ULift.up ((compatibleRootCoordinate K ℓ hℓ hunit r).map_add a.down b.down)

/-- Reduction commutes with the chosen coordinate and root power. -/
theorem liftedCompatibleRootCoordinate_transition (K : Type u) [Field K] [IsSepClosed K]
    (ℓ : ℕ) (hℓ : 0 < ℓ) (hunit : IsUnit (ℓ : K)) (r : ℕ) :
    liftedZmodPowerReduction.{u} ℓ r ≫
        (liftedCompatibleRootCoordinate K ℓ hℓ hunit r).toAddCommGrpIso.hom =
      (liftedCompatibleRootCoordinate K ℓ hℓ hunit (r + 1)).toAddCommGrpIso.hom ≫
        AddCommGrpCat.uliftFunctor.{u + 1, u}.map
          (AddCommGrpCat.ofHom (rootPowerTransition K ℓ r).toAdditive) := by
  apply AddCommGrpCat.ext
  intro a
  let a' : ULift.{u + 1} (ZMod (ℓ ^ (r + 1))) := a
  apply ULift.ext
  apply (Additive.toMul (α := rootsOfUnity (ℓ ^ r) K)).injective
  exact (compatibleRootCoordinate_transition K ℓ hℓ hunit r a'.down).symm

/-- Compose a coefficient square with a sheaf square through a functor;
the proof stays abstract before any site is substituted. -/
theorem composeMappedTransitionSquare
    {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {A B X Y : C} {S T : D}
    (d : A ⟶ B) (h : X ⟶ Y) (a : A ⟶ X) (b : B ⟶ Y)
    (s : F.obj X ⟶ S) (t : F.obj Y ⟶ T) (p : S ⟶ T)
    (hc : d ≫ b = a ≫ h) (hs : F.map h ≫ t = s ≫ p) :
    F.map d ≫ (F.map b ≫ t) = (F.map a ≫ s) ≫ p := by
  calc
    _ = F.map (d ≫ b) ≫ t := by rw [CategoryTheory.Functor.map_comp, Category.assoc]
    _ = F.map (a ≫ h) ≫ t := congrArg (fun f => F.map f ≫ t) hc
    _ = (F.map a ≫ s) ≫ p := by
      rw [CategoryTheory.Functor.map_comp, Category.assoc, hs, Category.assoc]

end Ladic
