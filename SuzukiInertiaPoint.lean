/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiOuterDiscComparison
import SuzukiGeometricCompactCover
import SuzukiPointDescent
import SuzukiChartInertia
import Suzuki.TameLaurent
import Suzuki.BorelExtension
import Ladic.SuzukiActualAiryCohomology

/-! The descended geometric parameter is the pullback of a point
defined over the marked tame quotient field. Thus the full local
inertia fixes the geometric base point. -/
noncomputable section
namespace Suzuki.InertiaPoint
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme Polynomial Ladic
set_option autoImplicit false

abbrev Base (n : ℕ) := TameBaseField GeometricConstants n (geometricFiniteEmbedding n)
private abbrev M (n : ℕ) := SecondExtension GeometricConstants n

def parameter (n : ℕ) : Base n := (tameQuotientS GeometricConstants n (geometricFiniteEmbedding n)) ^ h n

theorem parameter_map (n : ℕ) :
    algebraMap (Base n) (M n) (parameter n) = ↑(secondParameterUnit n ^ D n) := by
  rw [parameter, map_pow, Units.val_pow_eq_pow_val]
  change (algebraMap (LaurentSeries GeometricConstants) (M n)
    (tameQuotientS GeometricConstants n (geometricFiniteEmbedding n) : LaurentSeries GeometricConstants)) ^ h n =
    (secondS GeometricConstants n) ^ D n
  rw [tameQuotientS_coe, map_pow, ← pow_mul]
  simp only [secondS, D, Nat.mul_comm (q n - 1)]

variable (n : ℕ) {k Ω : Type} [Field k] [Field Ω]
  [Algebra k (Base n)] [Algebra k (M n)] [IsScalarTower k (Base n) (M n)]
  [Algebra (Base n) Ω] [Algebra (M n) Ω] [IsScalarTower (Base n) (M n) Ω]

abbrev b := coverParameterPoint (k := k) (F := Ω) (↑(secondParameterUnit n ^ D n)⁻¹ : M n)

theorem parameter_factors :
    b (k := k) (Ω := Ω) n = coverParameterPoint (k := k) (F := Ω) (parameter n)⁻¹ := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro a
    change algebraMap (M n) Ω (aeval _ (C a)) = algebraMap (Base n) Ω (aeval _ (C a))
    simp only [aeval_C]
    rw [IsScalarTower.algebraMap_apply k (Base n) (M n), ← IsScalarTower.algebraMap_apply]
  · change algebraMap (M n) Ω (aeval _ X) = algebraMap (Base n) Ω (aeval _ X)
    simp only [aeval_X, Units.val_inv_eq_inv_val, map_inv₀]
    rw [← parameter_map, ← IsScalarTower.algebraMap_apply]

theorem fixed (σ : Ω ≃ₐ[Base n] Ω) :
    Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ b (k := k) n = b (k := k) n := by
  rw [parameter_factors]
  change Spec.map _ ≫ (Spec.map _ ≫ _) = _
  rw [← Category.assoc, ← Spec.map_comp]
  congr 1
  exact congrArg Spec.map (CommRingCat.hom_ext σ.toAlgHom.comp_algebraMap)

end Suzuki.InertiaPoint
