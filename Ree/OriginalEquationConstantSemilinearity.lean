/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.GeneratingTowerSemilinearEquivalence
import Ree.RationalEquationGalois
import Ree.RationalConstantField
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Canonical coefficient semilinearity on the same original Ree equation
field. The extension is constructed and normalized to fix all three
equation coordinates. This fixes the field-level ambiguity left by
arbitrary finite-constant descent. Arithmetic quotient-coordinate
normalization and comparison with the original Fourier sheaf are separate. -/
noncomputable section
namespace Ree.RationalEquationField
open CoordinateChange
open scoped Classical
set_option autoImplicit false

def originalEquationCoefficientBaseAut (n : ℕ)
    (a : LaurentTower.Constants n ≃+* LaurentTower.Constants n) : Base n ≃+* Base n :=
  IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv a)

theorem originalEquationCoefficientBaseAut_X (n : ℕ)
    (a : LaurentTower.Constants n ≃+* LaurentTower.Constants n) :
    originalEquationCoefficientBaseAut n a RatFunc.X = RatFunc.X := by
  have he := IsFractionRing.ringEquivOfRingEquiv_algebraMap
    (K := Base n) (L := Base n) (Polynomial.mapEquiv a) Polynomial.X
  simpa only [originalEquationCoefficientBaseAut, Polynomial.mapEquiv_apply,
    Polynomial.map_X, RatFunc.algebraMap_X] using he

theorem originalEquationCoefficientBaseAut_constant (n : ℕ)
    (a : LaurentTower.Constants n ≃+* LaurentTower.Constants n) (c : LaurentTower.Constants n) :
    originalEquationCoefficientBaseAut n a (algebraMap (LaurentTower.Constants n) (Base n) c) =
      algebraMap (LaurentTower.Constants n) (Base n) (a c) := by
  have he := IsFractionRing.ringEquivOfRingEquiv_algebraMap
    (K := Base n) (L := Base n) (Polynomial.mapEquiv a) (Polynomial.C c)
  rw [IsScalarTower.algebraMap_apply (LaurentTower.Constants n)
    (Polynomial (LaurentTower.Constants n)) (Base n)]
  change originalEquationCoefficientBaseAut n a
      (algebraMap (Polynomial (LaurentTower.Constants n)) (Base n) (Polynomial.C c)) =
    algebraMap (Polynomial (LaurentTower.Constants n)) (Base n) (Polynomial.C (a c))
  simpa only [originalEquationCoefficientBaseAut, Polynomial.mapEquiv_apply,
    Polynomial.map_C, RingEquiv.coe_toRingHom] using he

private theorem actual_coordinate_orbit (n : ℕ) (y : Coordinates (embeddedField n))
    (T : embeddedField n) (hy : IsSolution n T y)
    (hT : (pole n) ^ (q n - 1) = T ^ (q n - 1)) :
    ∃ s : embeddedField n ≃ₐ[Base n] embeddedField n,
      mapCoordinates s.toRingEquiv.toRingHom (coordinates n) = y := by
  let j : embeddedField n →+* LaurentTower.Extension n := (embeddedField n).val.toRingHom
  have hj : mapCoordinates j (coordinates n) = LaurentTower.coordinates n := rfl
  have hpy : IsSolution n (j T) (mapCoordinates j y) :=
    mapCoordinates_solution n T y j hy
  have hpt : LaurentTower.pole n ^ (q n - 1) = (j T) ^ (q n - 1) := by
    have he := congrArg j hT
    have hjp : j (pole n) = LaurentTower.pole n := pole_coe n
    rw [map_pow, map_pow, hjp] at he
    exact he
  obtain ⟨s, hs⟩ := LaurentTower.solution_automorphism_exists n (j T)
    (mapCoordinates j y) hpy hpt
  refine ⟨restriction n s, ?_⟩
  apply mapCoordinates_injective j
  exact (restriction_coordinates n s).trans hs

theorem originalEquationConstantSemilinear_exists (n : ℕ)
    (a : LaurentTower.Constants n ≃+* LaurentTower.Constants n) :
    ∃ e : embeddedField n ≃+* embeddedField n,
      (∀ b : Base n, e (algebraMap (Base n) (embeddedField n) b) =
        algebraMap (Base n) (embeddedField n) (originalEquationCoefficientBaseAut n a b)) ∧
      mapCoordinates e.toRingHom (coordinates n) = coordinates n := by
  let b := originalEquationCoefficientBaseAut n a
  have ht : b (quotient n) = quotient n := by
    change b (RatFunc.X⁻¹) = RatFunc.X⁻¹
    rw [map_inv₀, originalEquationCoefficientBaseAut_X]
  letI : Fintype (ReeField n) := Fintype.ofFinite _
  have hc : Fintype.card (ReeField n) = q n := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 (2 * n + 1) (by omega)
  obtain ⟨e, he⟩ := generatingTower_semilinear_equiv_exists (Base n) (embeddedField n)
    n (quotient n) (pole n) (coordinates n) (equations n) (quotient_equation n)
    (generators n) (ReeField n) (finiteConstants n) hc b ht
  have hy : IsSolution n (e (pole n)) (mapCoordinates e.toRingHom (coordinates n)) :=
    mapCoordinates_solution n (pole n) (coordinates n) e.toRingHom (equations n)
  have hq : (pole n) ^ (q n - 1) = e (pole n) ^ (q n - 1) := by
    rw [← map_pow, quotient_equation, he, ht]
  obtain ⟨s, hs⟩ := actual_coordinate_orbit n _ _ hy hq
  refine ⟨e.trans s.symm.toRingEquiv, ?_, ?_⟩
  · intro z
    change s.symm (e (algebraMap (Base n) (embeddedField n) z)) = _
    rw [he, s.symm.commutes]
  · change mapCoordinates s.symm.toRingEquiv.toRingHom
      (mapCoordinates e.toRingHom (coordinates n)) = coordinates n
    rw [← hs]
    apply Coordinates.ext <;> exact s.symm_apply_apply _

def originalEquationConstantSemilinear (n : ℕ)
    (a : LaurentTower.Constants n ≃+* LaurentTower.Constants n) :
    embeddedField n ≃+* embeddedField n :=
  Classical.choose (originalEquationConstantSemilinear_exists n a)

theorem originalEquationConstantSemilinear_base (n : ℕ)
    (a : LaurentTower.Constants n ≃+* LaurentTower.Constants n) (b : Base n) :
    originalEquationConstantSemilinear n a (algebraMap (Base n) (embeddedField n) b) =
      algebraMap (Base n) (embeddedField n) (originalEquationCoefficientBaseAut n a b) :=
  (Classical.choose_spec (originalEquationConstantSemilinear_exists n a)).1 b

theorem originalEquationConstantSemilinear_coordinates (n : ℕ)
    (a : LaurentTower.Constants n ≃+* LaurentTower.Constants n) :
    mapCoordinates (originalEquationConstantSemilinear n a).toRingHom (coordinates n) =
      coordinates n :=
  (Classical.choose_spec (originalEquationConstantSemilinear_exists n a)).2

theorem originalEquationConstantSemilinear_constant (n : ℕ)
    (a : LaurentTower.Constants n ≃+* LaurentTower.Constants n) (c : LaurentTower.Constants n) :
    originalEquationConstantSemilinear n a
        (algebraMap (LaurentTower.Constants n) (embeddedField n) c) =
      algebraMap (LaurentTower.Constants n) (embeddedField n) (a c) := by
  rw [IsScalarTower.algebraMap_apply (LaurentTower.Constants n) (Base n) (embeddedField n),
    originalEquationConstantSemilinear_base, originalEquationCoefficientBaseAut_constant,
    ← IsScalarTower.algebraMap_apply (LaurentTower.Constants n) (Base n) (embeddedField n)]

end Ree.RationalEquationField
