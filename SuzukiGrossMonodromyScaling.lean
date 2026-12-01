/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossMonodromyBaseTransport

/-! The marked Gross coordinate is the inverse Laurent parameter.
Scaling it by the inverse normalization scalar and applying the relative
power produces the unchanged descended Katz geometric point. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open AlgebraicGeometry CategoryTheory Ladic Polynomial

variable {k : Type} [Field k]

def laurentScaleRingHom (κ : kˣ) : LaurentPolynomial k →+* LaurentPolynomial k :=
  LaurentPolynomial.eval₂ LaurentPolynomial.C
    (Units.map LaurentPolynomial.C.toMonoidHom κ * laurentPowerVariableUnit k)

def laurentScaleSchemeMap (κ : kˣ) : multiplicativeLine k ⟶ multiplicativeLine k :=
  Spec.map (CommRingCat.ofHom (laurentScaleRingHom κ))

theorem multiplicativeLinePoint_scale {K : Type} [Field K] [Algebra k K]
    (a : Kˣ) (κ : kˣ) :
    multiplicativeLinePoint k K a ≫ laurentScaleSchemeMap κ =
      multiplicativeLinePoint k K (Units.map (algebraMap k K).toMonoidHom κ * a) := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  change (LaurentPolynomial.eval₂ (algebraMap k K) a).comp (laurentScaleRingHom κ) =
    LaurentPolynomial.eval₂ (algebraMap k K) (Units.map (algebraMap k K).toMonoidHom κ * a)
  apply IsLocalization.ringHom_ext (Submonoid.powers (X : k[X]))
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent,
      Polynomial.toLaurent_C, laurentScaleRingHom, LaurentPolynomial.eval₂_C]
  · simp only [RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent,
      Polynomial.toLaurent_X, laurentScaleRingHom, LaurentPolynomial.eval₂_T, zpow_one,
      Units.val_mul, map_mul, Units.coe_map]
    change LaurentPolynomial.eval₂ (algebraMap k K) a (LaurentPolynomial.C (κ : k)) *
      LaurentPolynomial.eval₂ (algebraMap k K) a (LaurentPolynomial.T 1) =
      algebraMap k K (κ : k) * (a : K)
    rw [LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, zpow_one]

local notation "kbar" => GeometricConstants
local notation "GrossBase" => LaurentSeries kbar
local notation "MarkedBase" => InertiaPoint.Base

/-- Gross `τ = localS` has a pole at the wild point; the coordinate on
the multiplicative line is its inverse. -/
def grossInverseUnit : GrossBaseˣ :=
  Units.mk0 (localParameter kbar) (localParameter_ne_zero kbar)

theorem chartBaseInGross_inverseUnit (n : ℕ) (κ : kbarˣ) :
    chartBaseInGross n κ (↑((comparisonUnit n)⁻¹) : MarkedBase n) =
      algebraMap kbar GrossBase (↑κ⁻¹ : kbar) * localParameter kbar := by
  have hval : (comparisonUnit n : MarkedBase n) =
      tameQuotientS kbar n (geometricFiniteEmbedding n) := rfl
  change laurentScaling kbar κ⁻¹ ((tameLaurentEquiv kbar n (geometricFiniteEmbedding n)).symm
    (↑((comparisonUnit n)⁻¹) : MarkedBase n)) = _
  rw [Units.val_inv_eq_inv_val, hval, ← tameLaurentEquiv_S, map_inv₀, AlgEquiv.symm_apply_apply,
    localS, inv_inv, laurentScaling_parameter]

variable {Ω : Type} [Field Ω] [Algebra GrossBase Ω]

/-- The map of punctured parameter lines used for comparison. -/
def grossToDescendedSchemeMap (n : ℕ) (κ : kbarˣ) :
    multiplicativeLine kbar ⟶ multiplicativeLine kbar :=
  laurentScaleSchemeMap κ⁻¹ ≫ laurentPowerSchemeMap kbar (h n)

/-- Pullback on the geometric fundamental groups, with the same
geometric point on both parameter lines. -/
def grossToDescendedFundamentalGroup [IsAlgClosed Ω] (n : ℕ) (κ : kbarˣ) :
    FiniteEtaleFundamentalGroup (descendedPoint (k := kbar) (Ω := Ω) grossInverseUnit) →*
      FiniteEtaleFundamentalGroup
        (descendedPoint (k := kbar) (Ω := Ω) grossInverseUnit ≫ grossToDescendedSchemeMap n κ) :=
  finiteEtaleBaseChangeFundamentalGroupMap (grossToDescendedSchemeMap n κ)
    (descendedPoint (k := kbar) (Ω := Ω) grossInverseUnit)

/-- The comparison points are related by the explicit inverse-coordinate
scaling, so the wild branch stays the marked one. -/
theorem grossPoint_scaledToChart (n : ℕ) (κ : kbarˣ) :
    letI := scaledChartBaseAlgebra n κ Ω
    descendedPoint (k := kbar) (Ω := Ω) grossInverseUnit ≫ laurentScaleSchemeMap κ⁻¹ =
      comparisonPoint (k := kbar) (Ω := Ω) n := by
  letI := scaledChartBaseAlgebra n κ Ω
  change (_ ≫ multiplicativeLinePoint kbar GrossBase grossInverseUnit) ≫ _ =
    _ ≫ multiplicativeLinePoint kbar (MarkedBase n) (comparisonUnit n)⁻¹
  rw [Category.assoc, multiplicativeLinePoint_scale]
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  change (algebraMap GrossBase Ω).comp
    (LaurentPolynomial.eval₂ (algebraMap kbar GrossBase)
      (Units.map (algebraMap kbar GrossBase).toMonoidHom κ⁻¹ * grossInverseUnit)) =
    (algebraMap (MarkedBase n) Ω).comp
      (LaurentPolynomial.eval₂ (algebraMap kbar (MarkedBase n)) (comparisonUnit n)⁻¹)
  apply IsLocalization.ringHom_ext (Submonoid.powers (X : kbar[X]))
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_C,
      LaurentPolynomial.eval₂_C]
    change algebraMap GrossBase Ω (algebraMap kbar GrossBase c) =
      algebraMap GrossBase Ω (chartBaseInGross n κ (algebraMap kbar (MarkedBase n) c))
    rw [(chartBaseInGross n κ).commutes]
  · simp only [RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_X,
      LaurentPolynomial.eval₂_T, zpow_one, Units.val_mul, Units.coe_map]
    change algebraMap GrossBase Ω
      (algebraMap kbar GrossBase (↑κ⁻¹ : kbar) * localParameter kbar) =
      algebraMap GrossBase Ω (chartBaseInGross n κ (↑((comparisonUnit n)⁻¹) : MarkedBase n))
    rw [chartBaseInGross_inverseUnit]

/-- Through the relative power map, the normalized Gross point becomes the
descended Katz point. All coordinates used are the inverses of the marked
pole coordinates. -/
theorem grossPoint_scaledToKatz (n : ℕ) (κ : kbarˣ) :
    letI := scaledChartBaseAlgebra n κ Ω
    (descendedPoint (k := kbar) (Ω := Ω) grossInverseUnit ≫ grossToDescendedSchemeMap n κ) ≫
      affineInclusion kbar =
      coverParameterPoint (k := kbar) (F := Ω) (InertiaPoint.parameter n)⁻¹ := by
  letI := scaledChartBaseAlgebra n κ Ω
  unfold grossToDescendedSchemeMap
  rw [← Category.assoc (descendedPoint (k := kbar) (Ω := Ω) grossInverseUnit),
    Category.assoc, grossPoint_scaledToChart n κ]
  unfold comparisonPoint descendedPoint
  simp only [Category.assoc, ← Category.assoc (multiplicativeLinePoint kbar (MarkedBase n)
    (comparisonUnit n)⁻¹), multiplicativeLinePoint_power]
  congr 1
  rw [multiplicativeLinePoint_affine]
  have he : ((((comparisonUnit n)⁻¹ : (MarkedBase n)ˣ) ^ h n : (MarkedBase n)ˣ) : MarkedBase n) =
      (InertiaPoint.parameter n)⁻¹ := by
    simp only [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, inv_pow]
    rfl
  rw [he]

end Suzuki.GrossMonodromy
