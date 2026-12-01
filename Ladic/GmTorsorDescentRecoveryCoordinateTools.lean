/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Algebra.Ring.ULift
public import Ladic.AbelianTorsorDifference
public import Ladic.AbelianSheafTorsorTransport
public import Ladic.TorsorUnitDifference

@[expose] public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v w
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- The affine regular-function identification, with its universe lift. -/
def affineLargeRingCoordinate (A : CommRingCat.{u}) :
    ULift.{u + 1} Γ(Spec A, ⊤) ≃+* A :=
  ULift.ringEquiv.trans (ΓSpecIso A).commRingCatIsoToRingEquiv

theorem affineLargeRingCoordinate_naturality {A B : CommRingCat.{u}} (f : A ⟶ B)
    (a : ULift.{u + 1} Γ(Spec A, ⊤)) :
    affineLargeRingCoordinate B (ULift.up ((Spec.map f).appTop a.down)) =
      f (affineLargeRingCoordinate A a) :=
  congrArg (fun k : Γ(Spec A, ⊤) ⟶ B => k a.down) (ΓSpecIso_naturality f)

/-- The unique translation is respected by transport of the acting unit
sheaf. This keeps the proof independent of affine geometric definitions. -/
theorem restrictedUnitTorsor_difference {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} (O : Sheaf J CommRingCat.{w})
    {G : Sheaf J Ab.{w}} (P : AbelianSheafTorsor G) (e : ringUnitsSheaf O ≅ G)
    {U : Cᵒᵖ} (p q : P.carrier.obj.obj U) :
    P.difference p q = e.hom.hom.app U
      (Additive.ofMul (torsorUnitDifference O (P.restrictIso e) p q)) :=
  P.difference_eq p q _ (torsorUnitDifference_act O (P.restrictIso e) p q)

end Ladic
