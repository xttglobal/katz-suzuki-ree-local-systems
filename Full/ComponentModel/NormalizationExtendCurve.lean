/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.P1Proper
import Full.CurveModel.CompactCurveStalks
import Full.CurveModel.Uniqueness
import Full.CurveModel.Extension
import Ladic.RelativeNormalizationFinite
import Ladic.RelativeNormalizationAffineModel
import Ladic.MonogenicNormalizationModels
import Ladic.RationalInversion
import NormalizedCurveAffineChart

/-! # The smooth complete curve of a function field over `ℙ¹_k` (any field `k`)

Characteristic-free copy of `Ree.DefiningField.PrymModel.compactCurve`
(`ReePrymProperModel.lean`) and of `Full.CurveModel.compactCurve_stalk_isDedekindDomain`, over
the two-chart line `P1 k` of `ASModel.lean` instead of the characteristic-3 `RationalBase`.

For a field `L` finite separable over `k(X)`, `pcCurve k L` is the relative normalization of
`P1 k` in `Spec L`; it is finite over `P1 k`, hence proper over `k`, and every local ring is a
Dedekind domain (charts `Spec (integralClosure k[X] L)` for `X` and `1/X`).
-/
noncomputable section
namespace Katz.ComponentModel
open Ladic CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable (k : Type) [Field k]
local notation "Q" => RatFunc k
local notation "σ" => RationalInversion.coordinateInversion k

/-- `T ↦ X⁻¹` from the overlap to `k(X)`. -/
def pcOverlapParameter : LaurentPolynomial k →+* Q :=
  LaurentPolynomial.eval₂ (algebraMap k Q) (Units.mk0 RatFunc.X (RatFunc.X_ne_zero (K := k)))⁻¹

theorem pcAffineParameter :
    (pcOverlapParameter k).comp (asOpposite k) = algebraMap k[X] Q := by
  apply Polynomial.ringHom_ext
  · intro a
    change pcOverlapParameter k (Polynomial.eval₂ LaurentPolynomial.C (LaurentPolynomial.T (-1)) (C a)) = _
    rw [eval₂_C]
    exact (LaurentPolynomial.eval₂_C ..).trans (IsScalarTower.algebraMap_apply k k[X] Q a)
  · change pcOverlapParameter k (Polynomial.eval₂ LaurentPolynomial.C (LaurentPolynomial.T (-1)) X) = _
    rw [eval₂_X, RatFunc.algebraMap_X]
    simpa only [pcOverlapParameter, Nat.cast_one, inv_inv, pow_one, Units.val_mk0] using!
      LaurentPolynomial.eval₂_T_neg_n
      (algebraMap k Q) (Units.mk0 RatFunc.X (RatFunc.X_ne_zero (K := k)))⁻¹ 1

theorem pcReciprocalParameter :
    (pcOverlapParameter k).comp (asLaurent k) = (σ).toRingHom.comp (algebraMap k[X] Q) := by
  apply Polynomial.ringHom_ext
  · intro a
    change pcOverlapParameter k (Polynomial.eval₂ LaurentPolynomial.C (LaurentPolynomial.T 1) (C a)) =
      σ (algebraMap k[X] Q (C a))
    rw [eval₂_C]
    have h : (algebraMap k[X] Q) (C a) = algebraMap k Q a :=
      (IsScalarTower.algebraMap_apply k k[X] Q a).symm
    rw [h, (σ).commutes]
    exact LaurentPolynomial.eval₂_C ..
  · change pcOverlapParameter k (Polynomial.eval₂ LaurentPolynomial.C (LaurentPolynomial.T 1) X) =
      σ (algebraMap k[X] Q X)
    rw [eval₂_X, RatFunc.algebraMap_X, RationalInversion.coordinateInversion_X]
    simpa only [pcOverlapParameter, Nat.cast_one, pow_one, Units.val_inv_eq_inv_val,
      Units.val_mk0] using!
      LaurentPolynomial.eval₂_T_n (algebraMap k Q) (Units.mk0 RatFunc.X (RatFunc.X_ne_zero (K := k)))⁻¹ 1

/-- The generic point `Spec k(X) → ℙ¹_k`. -/
def pcGenericPoint : Spec (.of Q) ⟶ P1 k :=
  Spec.map (CommRingCat.ofHom (algebraMap k[X] Q)) ≫ P1.affine k

theorem pcGenericPoint_reciprocal :
    Spec.map (CommRingCat.ofHom ((σ).toRingHom.comp (algebraMap k[X] Q))) ≫ P1.infinity k =
      pcGenericPoint k := by
  unfold pcGenericPoint
  rw [← pcReciprocalParameter, ← pcAffineParameter]
  change Spec.map (CommRingCat.ofHom (asLaurent k) ≫ CommRingCat.ofHom (pcOverlapParameter k)) ≫ _ =
    Spec.map (CommRingCat.ofHom (asOpposite k) ≫ CommRingCat.ofHom (pcOverlapParameter k)) ≫ _
  rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc]
  exact congrArg (fun m => Spec.map (CommRingCat.ofHom (pcOverlapParameter k)) ≫ m)
    (pushout.condition (f := P1.negative k) (g := P1.positive k)).symm

variable (F : Type) [CommRing F] [Algebra (RatFunc k) F]

/-- `Spec F → Spec k(X) → ℙ¹_k`. -/
def pcGenericMorphism : Spec (.of F) ⟶ P1 k :=
  Spec.map (CommRingCat.ofHom (algebraMap Q F)) ≫ pcGenericPoint k

instance pcGenericMorphism_quasiCompact : QuasiCompact (pcGenericMorphism k F) := by
  letI : QuasiSeparatedSpace (P1 k) := quasiSeparatedSpace_of_quasiSeparated (P1.structure k)
  infer_instance

/-- **The complete curve of `F` over `ℙ¹_k`** (relative normalization). -/
abbrev pcCurve : Scheme := (pcGenericMorphism k F).normalization

/-- `pcCurve → ℙ¹_k`. -/
abbrev pcCover : pcCurve k F ⟶ P1 k := (pcGenericMorphism k F).fromNormalization

section Field
variable (L : Type) [Field L] [Algebra (RatFunc k) L] [FiniteDimensional (RatFunc k) L]
  [Algebra.IsSeparable (RatFunc k) L]

/-- The chart ring map `k[X] → L` through an automorphism of `k(X)`. -/
abbrev pcChartMap (e : Q ≃ₐ[k] Q) : k[X] →+* L :=
  (algebraMap Q L).comp (e.toRingHom.comp (algebraMap k[X] Q))

theorem pcFiniteChart (e : Q ≃ₐ[k] Q) :
    IsFinite (Spec.map (CommRingCat.ofHom (pcChartMap k L e))).fromNormalization := by
  let R := k[X]
  let φ := pcChartMap k L e
  apply specRelativeNormalization_isFinite φ
  letI : Algebra R L := φ.toAlgebra
  letI : SMul R L := Algebra.toSMul
  have transported := fractionRing_transport_field (R := R) e.toRingEquiv
  letI : Algebra R Q := (e.toRingHom.comp (algebraMap k[X] (RatFunc k))).toAlgebra
  letI : SMul R Q := Algebra.toSMul
  letI : IsFractionRing R Q := transported
  letI : IsScalarTower R Q L := IsScalarTower.of_algebraMap_eq' rfl
  let N := integralClosure R L
  letI : Algebra R N := inferInstanceAs (Algebra R (integralClosure R L))
  letI : SMul R N := Algebra.toSMul
  letI : Algebra N L := N.toAlgebra
  letI : SMul N L := Algebra.toSMul
  letI : IsScalarTower R N L := IsScalarTower.of_algebraMap_eq' rfl
  exact IsIntegralClosure.finite R Q L N

theorem pcChart_affine :
    Spec.map (CommRingCat.ofHom (pcChartMap k L (AlgEquiv.refl : Q ≃ₐ[k] Q))) ≫ P1.affine k =
      pcGenericMorphism k L := by
  change Spec.map (CommRingCat.ofHom (algebraMap k[X] Q) ≫ CommRingCat.ofHom (algebraMap Q L)) ≫ _ = _
  rw [Spec.map_comp, Category.assoc]; rfl

theorem pcChart_infinity :
    Spec.map (CommRingCat.ofHom (pcChartMap k L σ)) ≫ P1.infinity k = pcGenericMorphism k L := by
  change Spec.map (CommRingCat.ofHom ((σ).toRingHom.comp (algebraMap k[X] Q)) ≫
    CommRingCat.ofHom (algebraMap Q L)) ≫ _ = _
  rw [Spec.map_comp, Category.assoc, pcGenericPoint_reciprocal]; rfl

theorem pcCover_finite : IsFinite (pcCover k L) := by
  let f := pcGenericMorphism k L
  let i := P1.affine k
  let j := P1.infinity k
  exact property_of_binary_pullbacks (@IsFinite) i j (P1.covered k) f.fromNormalization
    (pullback.fst f.fromNormalization i) (pullback.fst f.fromNormalization j)
    (pullback.snd f.fromNormalization i) (pullback.snd f.fromNormalization j)
    (IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _)
    (relativeNormalization_chartFinite f _ i (pcChart_affine k L) (pcFiniteChart k L _))
    (relativeNormalization_chartFinite f _ j (pcChart_infinity k L) (pcFiniteChart k L _))

/-- The structure map `pcCurve → Spec k`. -/
abbrev pcStructure : pcCurve k L ⟶ Spec (.of k) := pcCover k L ≫ P1.structure k

instance pcStructure_proper : IsProper (pcStructure k L) := by
  letI := pcCover_finite k L
  infer_instance

theorem pcChart_isDedekindDomain (e : Q ≃ₐ[k] Q) :
    letI := (pcChartMap k L e).toAlgebra
    IsDedekindDomain (integralClosure k[X] L) := by
  let R := k[X]
  letI : Algebra R L := (pcChartMap k L e).toAlgebra
  letI : SMul R L := Algebra.toSMul
  have transported := fractionRing_transport_field (R := R) e.toRingEquiv
  letI : Algebra R Q := (e.toRingHom.comp (algebraMap k[X] (RatFunc k))).toAlgebra
  letI : SMul R Q := Algebra.toSMul
  letI : IsFractionRing R Q := transported
  letI : IsScalarTower R Q L := IsScalarTower.of_algebraMap_eq' rfl
  exact integralClosure.isDedekindDomain R Q L

/-- The affine chart `Spec (integralClosure k[X] L) → pcCurve` (coordinate `X`). -/
abbrev pcAffineChart :=
  Katz.NormalizedCurve.affineChart (pcChartMap k L (AlgEquiv.refl : Q ≃ₐ[k] Q)) (P1.affine k)
    (pcGenericMorphism k L) (pcChart_affine k L)

/-- The chart at infinity (coordinate `1/X`). -/
abbrev pcInfinityChart :=
  Katz.NormalizedCurve.affineChart (pcChartMap k L σ) (P1.infinity k)
    (pcGenericMorphism k L) (pcChart_infinity k L)

theorem pcCharts_cover (x : pcCurve k L) :
    (∃ z, pcAffineChart k L z = x) ∨ (∃ z, pcInfinityChart k L z = x) := by
  rcases P1.covered k (pcCover k L x) with ⟨y, hy⟩ | ⟨y, hy⟩
  · exact Or.inl ((Katz.NormalizedCurve.affineChart_range _ _ _ (pcChart_affine k L) x).mpr ⟨y, hy⟩)
  · exact Or.inr ((Katz.NormalizedCurve.affineChart_range _ _ _ (pcChart_infinity k L) x).mpr ⟨y, hy⟩)

theorem pcCurve_stalk_isDedekindDomain (x : pcCurve k L) :
    IsDedekindDomain ((pcCurve k L).presheaf.stalk x) := by
  rcases pcCharts_cover k L x with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · haveI := pcChart_isDedekindDomain k L (AlgEquiv.refl : Q ≃ₐ[k] Q)
    exact Full.CurveModel.stalk_isDedekindDomain_of_chart _ z
  · haveI := pcChart_isDedekindDomain k L σ
    exact Full.CurveModel.stalk_isDedekindDomain_of_chart _ z

theorem pcCurve_stalk_valuationRing (x : pcCurve k L) :
    ValuationRing ((pcCurve k L).presheaf.stalk x) := by
  haveI := pcCurve_stalk_isDedekindDomain k L x
  by_cases h : IsField ((pcCurve k L).presheaf.stalk x)
  · letI := h.toField
    infer_instance
  · exact ((IsDiscreteValuationRing.TFAE ((pcCurve k L).presheaf.stalk x) h).out 1 2).mpr ‹_›

end Field

end Katz.ComponentModel
