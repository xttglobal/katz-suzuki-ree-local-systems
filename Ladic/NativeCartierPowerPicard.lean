/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeCartierPowerTensor
public import Ladic.CartierNativeGeometricLine
public import Ladic.NativeGeometricPicardTorsion

/-! Cartier ideal powers represent the nonnegative multiples of their
geometric Picard class, by the proved tensor morphism. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem nativeEffectiveCartierPower_picard_add {X : Scheme.{u}}
    (D : EffectiveCartierDivisorData X) (a b : ℕ) :
    nativeGeometricPicardMk X (effectiveCartierNativeLine (nativeEffectiveCartierPower D (a + b))) =
      nativeGeometricPicardMk X (effectiveCartierNativeLine (nativeEffectiveCartierPower D a)) +
        nativeGeometricPicardMk X (effectiveCartierNativeLine (nativeEffectiveCartierPower D b)) := by
  have h := (nativeGeometricPicardMk_eq_iff X
    (nativeGeometricLineTensor X
      (effectiveCartierNativeLine (nativeEffectiveCartierPower D a))
      (effectiveCartierNativeLine (nativeEffectiveCartierPower D b)))
    (effectiveCartierNativeLine (nativeEffectiveCartierPower D (a + b)))).mpr
      ⟨nativeCartierPowerTensorIso D a b⟩
  exact h.symm.trans (nativeGeometricPicardMk_tensor X _ _)

theorem nativeEffectiveCartierPower_picard_one {X : Scheme.{u}}
    (D : EffectiveCartierDivisorData X) :
    nativeGeometricPicardMk X (effectiveCartierNativeLine (nativeEffectiveCartierPower D 1)) =
      nativeGeometricPicardMk X (effectiveCartierNativeLine D) := by
  apply (nativeGeometricPicardMk_eq_iff X _ _).mpr
  change Nonempty (idealSheafModule (D.idealSheaf ^ 1) ≅ idealSheafModule D.idealSheaf)
  rw [pow_one]
  exact ⟨Iso.refl _⟩

theorem nativeEffectiveCartierPower_picard {X : Scheme.{u}}
    (D : EffectiveCartierDivisorData X) (k : ℕ) :
    nativeGeometricPicardMk X (effectiveCartierNativeLine (nativeEffectiveCartierPower D k)) =
      k • nativeGeometricPicardMk X (effectiveCartierNativeLine D) := by
  induction k with
  | zero =>
    simp only [zero_nsmul]
    have h := (nativeEffectiveCartierPower_picard_add D 0 0).symm
    apply add_right_cancel
    exact h.trans (zero_add _).symm
  | succ k ih =>
    rw [nativeEffectiveCartierPower_picard_add D k 1, ih,
      nativeEffectiveCartierPower_picard_one, succ_nsmul]

theorem nativeEffectiveCartierInversePower_picard {X : Scheme.{u}}
    (D : EffectiveCartierDivisorData X) (k : ℕ) :
    nativeGeometricPicardMk X (effectiveCartierInverseLine (nativeEffectiveCartierPower D k)) =
      -(k • nativeGeometricPicardMk X (effectiveCartierNativeLine D)) := by
  rw [effectiveCartierInverseLine_picard, nativeEffectiveCartierPower_picard]

def nativeEffectiveCartierPowerTensorLineIso {X : Scheme.{u}}
    (D : EffectiveCartierDivisorData X) (k : ℕ) :
    idealSheafModule (D.idealSheaf ^ k) ≅
      moduleLineTensorPower X.sheaf (idealSheafModule D.idealSheaf) k :=
  Classical.choice ((nativeGeometricPicardMk_eq_iff X
    (effectiveCartierNativeLine (nativeEffectiveCartierPower D k))
    (nativeGeometricLineTensorPower X (effectiveCartierNativeLine D) k)).mp
      ((nativeEffectiveCartierPower_picard D k).trans
        (nativeGeometricPicardMk_tensorPower X (effectiveCartierNativeLine D) k).symm))

end Ladic
