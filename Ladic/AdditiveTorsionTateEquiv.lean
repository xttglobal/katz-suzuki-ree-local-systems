/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AdditiveTorsionTower

/-! Additive equivalences preserve torsion subgroups and their Tate systems. -/

@[expose] public noncomputable section
universe u v
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Restrict an additive equivalence to its n-torsion subgroups. -/
def additiveTorsionEquiv {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (n : ℕ) : additiveTorsionSubgroup A n ≃+ additiveTorsionSubgroup B n where
  toFun x := ⟨e x.val, by
    change n • e x.val = 0
    exact (map_nsmul e n x.val).symm.trans ((congrArg e x.property).trans e.map_zero)⟩
  invFun y := ⟨e.symm y.val, by
    change n • e.symm y.val = 0
    exact (map_nsmul e.symm n y.val).symm.trans
      ((congrArg e.symm y.property).trans e.symm.map_zero)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_add' x y := Subtype.ext (e.map_add x.val y.val)

/-- Additive equivalences commute with multiplication transition maps. -/
theorem additiveTorsionEquiv_transition {A : Type u} {B : Type v}
    [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) (ℓ r : ℕ)
    (x : additiveTorsionSubgroup A (ℓ ^ (r + 1))) :
    additiveTorsionEquiv e (ℓ ^ r) (additiveTorsionTransition A ℓ r x) =
      additiveTorsionTransition B ℓ r (additiveTorsionEquiv e (ℓ ^ (r + 1)) x) :=
  Subtype.ext (map_nsmul e ℓ x.val)

def additiveTorsionTateEquiv {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (ℓ : ℕ) : additiveTorsionTate A ℓ ≃+ additiveTorsionTate B ℓ := by
  change compatibleSequenceSubgroup (fun r => additiveTorsionSubgroup A (ℓ ^ r))
      (additiveTorsionTransition A ℓ) ≃+
    compatibleSequenceSubgroup (fun r => additiveTorsionSubgroup B (ℓ ^ r))
      (additiveTorsionTransition B ℓ)
  exact compatibleSequenceEquiv
    (A := fun r => additiveTorsionSubgroup A (ℓ ^ r))
    (B := fun r => additiveTorsionSubgroup B (ℓ ^ r))
    (additiveTorsionTransition A ℓ) (additiveTorsionTransition B ℓ)
    (fun r => additiveTorsionEquiv e (ℓ ^ r))
    (fun r x => additiveTorsionEquiv_transition e ℓ r x)

theorem additiveTorsionTateEquiv_coordinate
    {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) (ℓ : ℕ)
    (x : additiveTorsionTate A ℓ) (r : ℕ) :
    ((additiveTorsionTateEquiv e ℓ x).val r).val = e (x.val r).val := rfl

end Ladic
