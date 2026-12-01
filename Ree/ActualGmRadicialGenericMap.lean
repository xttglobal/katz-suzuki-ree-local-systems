/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ActualGmRadicialPowerMap
public import Ladic.LaurentRationalFunctionField

/-! The canonical generic point of the standard Gm and its exact
relative q-power square. This uses the full quotient coordinate of the
retained normalization; it does not identify it with the old Borel-field
embedding into the original equation field. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def reeStandardGmCanonicalGenericPoint (n : ℕ) :
    Spec (.of (RatFunc (LaurentTower.Constants n))) ⟶
      Spec (.of (LaurentPolynomial (LaurentTower.Constants n))) :=
  Spec.map (CommRingCat.ofHom
    (Ladic.laurentRationalEmbedding (LaurentTower.Constants n)).toRingHom)

theorem reeStandardGmPowerAlgebraMap_generic (n : ℕ) :
    (Ladic.rationalRelativeFrobenius (LaurentTower.Constants n) 3 (2 * n + 1)).toRingHom.comp
        (Ladic.laurentRationalEmbedding (LaurentTower.Constants n)).toRingHom =
      (Ladic.laurentRationalEmbedding (LaurentTower.Constants n)).toRingHom.comp
        (reeStandardGmPowerAlgebraMap n).toRingHom :=
  Ladic.laurentRationalEmbedding_intertwines (LaurentTower.Constants n)
    (Ladic.rationalRelativeFrobenius (LaurentTower.Constants n) 3 (2 * n + 1))
    (reeStandardGmPowerAlgebraMap n) (3 ^ (2 * n + 1))
    (Ladic.rationalRelativeFrobenius_variable _ _ _) (reeStandardGmPowerAlgebraMap_variable n)

theorem reeStandardGmCanonicalGenericPoint_power_fac (n : ℕ) :
    reeStandardGmCanonicalGenericPoint n ≫ reeStandardGmPowerMap n =
      Spec.map (CommRingCat.ofHom
        (Ladic.rationalRelativeFrobenius (LaurentTower.Constants n) 3 (2 * n + 1)).toRingHom) ≫
          reeStandardGmCanonicalGenericPoint n := by
  rw [reeStandardGmCanonicalGenericPoint, reeStandardGmPowerMap,
    ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact (reeStandardGmPowerAlgebraMap_generic n).symm

theorem reeStandardGmPowerAlgebraMap_injective (n : ℕ) :
    Function.Injective (reeStandardGmPowerAlgebraMap n) := by
  intro a b h
  apply Ladic.laurentRationalEmbedding_injective
  apply (Ladic.rationalRelativeFrobenius (LaurentTower.Constants n) 3 (2 * n + 1)).injective
  have ha := RingHom.congr_fun (reeStandardGmPowerAlgebraMap_generic n) a
  have hb := RingHom.congr_fun (reeStandardGmPowerAlgebraMap_generic n) b
  simp only [RingHom.comp_apply] at ha hb
  change (Ladic.rationalRelativeFrobenius (LaurentTower.Constants n) 3 (2 * n + 1)).toRingHom
      ((Ladic.laurentRationalEmbedding (LaurentTower.Constants n)).toRingHom a) =
    (Ladic.rationalRelativeFrobenius (LaurentTower.Constants n) 3 (2 * n + 1)).toRingHom
      ((Ladic.laurentRationalEmbedding (LaurentTower.Constants n)).toRingHom b)
  change (reeStandardGmPowerAlgebraMap n).toRingHom a =
    (reeStandardGmPowerAlgebraMap n).toRingHom b at h
  exact ha.trans
    ((congrArg (Ladic.laurentRationalEmbedding (LaurentTower.Constants n)).toRingHom h).trans hb.symm)

end Ree.RationalEquationField
