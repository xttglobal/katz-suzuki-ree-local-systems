/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ActualGmMarkedNormalization
public import Ladic.RationalRelativeFrobenius

/-! The q-power map on the standard Gm, transported through the retained
original marked normalization. The coefficient field is fixed. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false

def reeStandardGmVariableUnit (n : ℕ) :
    (LaurentPolynomial (LaurentTower.Constants n))ˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1)
  val_inv := by
    rw [← LaurentPolynomial.T_add]
    exact LaurentPolynomial.T_zero
  inv_val := by
    rw [← LaurentPolynomial.T_add]
    exact LaurentPolynomial.T_zero

def reeStandardGmPowerAlgebraMap (n : ℕ) :
    LaurentPolynomial (LaurentTower.Constants n) →ₐ[LaurentTower.Constants n]
      LaurentPolynomial (LaurentTower.Constants n) where
  toRingHom := LaurentPolynomial.eval₂
    (algebraMap (LaurentTower.Constants n)
      (LaurentPolynomial (LaurentTower.Constants n)))
    ((reeStandardGmVariableUnit n) ^ (3 ^ (2 * n + 1)))
  commutes' c := by
    simp [LaurentPolynomial.algebraMap_apply]

theorem reeStandardGmPowerAlgebraMap_variable (n : ℕ) :
    reeStandardGmPowerAlgebraMap n (LaurentPolynomial.T 1) =
      LaurentPolynomial.T (3 ^ (2 * n + 1) : ℕ) := by
  change LaurentPolynomial.eval₂ _ _ (LaurentPolynomial.T 1) = _
  simp [reeStandardGmVariableUnit, LaurentPolynomial.T_pow]

def reeStandardGmPowerMap (n : ℕ) :
    Spec (.of (LaurentPolynomial (LaurentTower.Constants n))) ⟶
      Spec (.of (LaurentPolynomial (LaurentTower.Constants n))) :=
  Spec.map (CommRingCat.ofHom (reeStandardGmPowerAlgebraMap n).toRingHom)

theorem reeStandardGmPowerMap_constants (n : ℕ) :
    reeStandardGmPowerMap n ≫ Spec.map (CommRingCat.ofHom
      (algebraMap (LaurentTower.Constants n)
        (LaurentPolynomial (LaurentTower.Constants n)))) =
      Spec.map (CommRingCat.ofHom (algebraMap (LaurentTower.Constants n)
        (LaurentPolynomial (LaurentTower.Constants n)))) := by
  rw [reeStandardGmPowerMap, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  change reeStandardGmPowerAlgebraMap n
    (algebraMap (LaurentTower.Constants n)
      (LaurentPolynomial (LaurentTower.Constants n)) c) = _
  exact (reeStandardGmPowerAlgebraMap n).commutes c

def reeActualFreeBaseRadicialPowerMap {n : ℕ} (hn : 1 ≤ n) :
    (reeFreeBaseOpen n).toScheme ⟶ (reeFreeBaseOpen n).toScheme :=
  (reeGmMarkedNormalization hn).openIso.hom ≫ reeStandardGmPowerMap n ≫
    (reeGmMarkedNormalization hn).openIso.inv

theorem reeActualFreeBaseRadicialPowerMap_normalization {n : ℕ} (hn : 1 ≤ n) :
    reeActualFreeBaseRadicialPowerMap hn ≫ (reeGmMarkedNormalization hn).openIso.hom =
      (reeGmMarkedNormalization hn).openIso.hom ≫ reeStandardGmPowerMap n := by
  simp [reeActualFreeBaseRadicialPowerMap]

end Ree.RationalEquationField
