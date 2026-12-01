/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossMonodromyGeometry
import SuzukiInertiaPoint
import SuzukiCoordinateComparison

/-! The Laurent comparison point and the point of the descended Fourier
sheaf agree through the relative power map. The completed cover comparison
applies to the field factor of the Gross fibre. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open AlgebraicGeometry CategoryTheory Ladic Polynomial

abbrev affineInclusion (k : Type) [Field k] :
    multiplicativeLine k ⟶ Spec (.of k[X]) :=
  Spec.map (CommRingCat.ofHom (Polynomial.toLaurent (R := k)))

theorem multiplicativeLinePoint_affine {k K : Type} [Field k] [Field K] [Algebra k K]
    (u : Kˣ) :
    multiplicativeLinePoint k K u ≫ affineInclusion k =
      Spec.map (CommRingCat.ofHom ((aeval (u : K) : k[X] →ₐ[k] K).toRingHom)) := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro f
  change LaurentPolynomial.eval₂ (algebraMap k K) u (Polynomial.toLaurent f) = _
  rw [LaurentPolynomial.eval₂_toLaurent]
  rfl

theorem multiplicativeLinePoint_power {k K : Type} [Field k] [Field K] [Algebra k K]
    (u : Kˣ) (m : ℕ) :
    multiplicativeLinePoint k K u ≫ laurentPowerSchemeMap k m =
      multiplicativeLinePoint k K (u ^ m) := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  change (LaurentPolynomial.eval₂ (algebraMap k K) u).comp (laurentPowerRingHom k m) =
    LaurentPolynomial.eval₂ (algebraMap k K) (u ^ m)
  apply IsLocalization.ringHom_ext (Submonoid.powers (X : k[X]))
  apply Polynomial.ringHom_ext
  · intro x
    simp only [RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_C,
      laurentPowerRingHom, LaurentPolynomial.eval₂_C]
  · simp only [RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_X,
      laurentPowerRingHom_variable, map_pow, LaurentPolynomial.eval₂_T, zpow_one]
    rfl

variable (n : ℕ)
local notation "TameBase" => InertiaPoint.Base n

def comparisonUnit : TameBaseˣ :=
  Units.mk0 (tameQuotientS GeometricConstants n (geometricFiniteEmbedding n)) (by
    rw [← tameLaurentEquiv_S]
    exact (_root_.map_ne_zero _).mpr (localS_ne_zero GeometricConstants))

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k (InertiaPoint.Base n)]
  [Algebra (InertiaPoint.Base n) Ω] [IsAlgClosed Ω]
  [Algebra k (SecondExtension GeometricConstants n)]
  [IsScalarTower k (InertiaPoint.Base n) (SecondExtension GeometricConstants n)]
  [Algebra (SecondExtension GeometricConstants n) Ω]
  [IsScalarTower (InertiaPoint.Base n) (SecondExtension GeometricConstants n) Ω]

abbrev comparisonPoint : Spec (.of Ω) ⟶ multiplicativeLine k :=
  descendedPoint (k := k) (Ω := Ω) (comparisonUnit n)⁻¹

/-- The marked Gross comparison line uses the inverse tame parameter.
The relative (h)-power is the radicial base change (t=u^h) on the
descended Fourier family. -/
theorem comparisonPoint_descended :
    comparisonPoint (k := k) (Ω := Ω) n ≫ laurentPowerSchemeMap k (h n) ≫ affineInclusion k =
      InertiaPoint.b (k := k) (Ω := Ω) n := by
  rw [InertiaPoint.parameter_factors]
  unfold comparisonPoint descendedPoint
  simp only [Category.assoc, ← Category.assoc (multiplicativeLinePoint k TameBase
    (comparisonUnit n)⁻¹), multiplicativeLinePoint_power]
  congr 1
  rw [multiplicativeLinePoint_affine]
  have he : ((((comparisonUnit n)⁻¹ : TameBaseˣ) ^ h n : TameBaseˣ) : TameBase) =
      (InertiaPoint.parameter n)⁻¹ := by
    simp only [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, inv_pow]
    rfl
  rw [he]

omit [IsAlgClosed Ω] in
/-- Apply the algebraic comparison to the two generated field factors,
with the simple-pole normalization already made on the quotient
coordinate. -/
theorem chartFieldMatchesGross [CharP Ω 2]
    (hn : 1 ≤ n) {Δ : Type*} [LinearOrderedCommGroupWithZero Δ]
    (v : Valuation Ω Δ)
    (a : SecondExtension GeometricConstants n →ₐ[TameBase] Ω)
    {L : Type} [Field L] [Algebra TameBase L] (aGross : L →ₐ[TameBase] Ω)
    {error : TameBase} {S R Z : Ω}
    (y : CoordinateComparison.IsSolution n (algebraMap TameBase Ω
      (tameQuotientS GeometricConstants n (geometricFiniteEmbedding n) + error)) S R Z)
    (hPole : 1 < v (algebraMap TameBase Ω
      (tameQuotientS GeometricConstants n (geometricFiniteEmbedding n))))
    (hBound : v (algebraMap TameBase Ω error) ≤ 1)
    (generated : aGross.fieldRange = IntermediateField.adjoin TameBase ({S, R, Z} : Set Ω))
    [HenselianLocalRing (v.comap a.fieldRange.val.toRingHom).valuationSubring]
    [HenselianLocalRing (v.comap (IntermediateField.adjoin TameBase
      ({S, R, Z} : Set Ω)).val.toRingHom).valuationSubring] :
    a.fieldRange = aGross.fieldRange :=
  (CoordinateComparison.secondExtension_comparison GeometricConstants n (geometricFiniteEmbedding n)
    a v hn y hPole hBound).trans generated.symm

end Suzuki.GrossMonodromy
