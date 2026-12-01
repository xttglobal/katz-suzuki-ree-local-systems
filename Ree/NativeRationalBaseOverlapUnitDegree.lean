/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.NativeRationalBaseOverlapConstants
import Ladic.NativeLaurentUnitExponent
import Ladic.NativePolynomialChartUnitConstants
import Mathlib.Algebra.Group.TypeTags.Hom

/-! The reciprocal-chart overlap integer exponent annihilates units
coming from either original polynomial chart. These are the real
relations needed to descend transition degree to Picard classes. -/
noncomputable section
namespace Ree.InfinityChart.RationalBase
open Ladic CategoryTheory AlgebraicGeometry Opposite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {K : Type} [Field K] [CharP K 3]

def nativeRationalBaseOverlapUnitDegree :
    Additive ((Γ(base (K := K), affine.opensRange ⊓ infinity.opensRange))ˣ) →+ ℤ :=
  nativeLaurentUnitExponentHom.comp
    (Units.map (nativeRationalBaseOverlapSectionsIso (K := K)).commRingCatIsoToRingEquiv.toMonoidHom).toAdditive

 theorem nativeRationalBaseOverlapUnitDegree_constant
    (u : Additive ((Γ(base (K := K), affine.opensRange ⊓ infinity.opensRange))ˣ))
    (a : K) (ha : a ≠ 0)
    (hu : u.toMul.val = structuralConstantSection (base (K := K))
      (schemeGlobalConstants structureMap) (affine.opensRange ⊓ infinity.opensRange) a) :
    nativeRationalBaseOverlapUnitDegree u = 0 := by
  apply nativeLaurentUnitExponent_eq _ ha
  change (nativeRationalBaseOverlapSectionsIso (K := K)).hom u.toMul.val =
    LaurentPolynomial.C a * LaurentPolynomial.T 0
  rw [hu, nativeRationalBaseOverlapSectionsIso_constant,
    LaurentPolynomial.T_zero, mul_one]

 theorem nativeRationalBaseOverlapUnitDegree_affine
    (u : (ringUnitsSheaf (base (K := K)).sheaf).obj.obj (op affine.opensRange)) :
    nativeRationalBaseOverlapUnitDegree
      ((ringUnitsSheaf (base (K := K)).sheaf).obj.map
        (homOfLE (inf_le_left : affine.opensRange ⊓ infinity.opensRange ≤ affine.opensRange)).op u) = 0 := by
  obtain ⟨a, ha, hu⟩ := nativeRationalBaseAffineUnit_is_base_constant u.toMul.val u.toMul.isUnit
  apply nativeRationalBaseOverlapUnitDegree_constant _ a ha
  change (base (K := K)).presheaf.map
    (homOfLE (inf_le_left : affine.opensRange ⊓ infinity.opensRange ≤ affine.opensRange)).op u.toMul.val = _
  exact (congrArg ((base (K := K)).presheaf.map _) hu).trans
    (structuralConstantSection_res (base (K := K)) (schemeGlobalConstants structureMap)
      (homOfLE inf_le_left) a)

 theorem nativeRationalBaseOverlapUnitDegree_infinity
    (u : (ringUnitsSheaf (base (K := K)).sheaf).obj.obj (op infinity.opensRange)) :
    nativeRationalBaseOverlapUnitDegree
      ((ringUnitsSheaf (base (K := K)).sheaf).obj.map
        (homOfLE (inf_le_right : affine.opensRange ⊓ infinity.opensRange ≤ infinity.opensRange)).op u) = 0 := by
  obtain ⟨a, ha, hu⟩ := nativeRationalBaseInfinityUnit_is_base_constant u.toMul.val u.toMul.isUnit
  apply nativeRationalBaseOverlapUnitDegree_constant _ a ha
  change (base (K := K)).presheaf.map
    (homOfLE (inf_le_right : affine.opensRange ⊓ infinity.opensRange ≤ infinity.opensRange)).op u.toMul.val = _
  exact (congrArg ((base (K := K)).presheaf.map _) hu).trans
    (structuralConstantSection_res (base (K := K)) (schemeGlobalConstants structureMap)
      (homOfLE inf_le_right) a)

end Ree.InfinityChart.RationalBase
