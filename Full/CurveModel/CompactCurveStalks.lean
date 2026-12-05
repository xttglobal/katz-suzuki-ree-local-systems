/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymProperModel
import NormalizedCurveAffineChart
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.IntegralClosure

/-! Every local ring of the library's compact curve `compactCurve k L` is a
Dedekind domain: the curve is covered by the two affine charts
`Spec (integralClosure k[X] L)` (for the coordinate and its inverse), and the
integral closure of `k[X]` in a finite separable extension of `k(X)` is Dedekind. -/
noncomputable section
namespace Full.CurveModel
open CategoryTheory AlgebraicGeometry Polynomial Ladic
open Ree.DefiningField.PrymModel Ree.InfinityChart
universe u
set_option backward.isDefEq.respectTransparency false

theorem stalk_isDedekindDomain_of_chart {X : Scheme.{u}} [IsIntegral X] {N : Type u} [CommRing N]
    [IsDedekindDomain N] (c : Spec (.of N) ⟶ X) [IsOpenImmersion c] (z : Spec (.of N)) :
    IsDedekindDomain (X.presheaf.stalk (c z)) := by
  let E : X.presheaf.stalk (c z) ≃+* Localization.AtPrime z.asIdeal :=
    (asIso (c.stalkMap z) ≪≫ Spec.stalkIso (.of N) z).commRingCatIsoToRingEquiv
  letI : Algebra N (X.presheaf.stalk (c z)) :=
    (E.symm.toRingHom.comp (algebraMap N (Localization.AtPrime z.asIdeal))).toAlgebra
  haveI : IsLocalization.AtPrime (X.presheaf.stalk (c z)) z.asIdeal :=
    (IsLocalization.isLocalization_iff_of_ringEquiv z.asIdeal.primeCompl E.symm).mp inferInstance
  exact IsLocalization.isDedekindDomain N z.asIdeal.primeCompl_le_nonZeroDivisors _

variable (k : Type) [Field k] [CharP k 3]
local notation "Q" => RatFunc k
local notation "σ" => RationalInversion.coordinateInversion k

variable (L : Type) [Field L] [Algebra (RatFunc k) L] [FiniteDimensional (RatFunc k) L]
  [Algebra.IsSeparable (RatFunc k) L]

/-- The chart ring map `k[X] → L` through an automorphism of `k(X)`. -/
abbrev chartRingMap (e : Q ≃ₐ[k] Q) : k[X] →+* L :=
  (algebraMap Q L).comp (e.toRingHom.comp (algebraMap k[X] Q))

theorem chart_isDedekindDomain (e : Q ≃ₐ[k] Q) :
    letI := (chartRingMap k L e).toAlgebra
    IsDedekindDomain (integralClosure k[X] L) := by
  let R := k[X]
  letI : Algebra R L := (chartRingMap k L e).toAlgebra
  letI : SMul R L := Algebra.toSMul
  have transported := fractionRing_transport_field (R := R) e.toRingEquiv
  letI : Algebra R Q := (e.toRingHom.comp (algebraMap k[X] (RatFunc k))).toAlgebra
  letI : SMul R Q := Algebra.toSMul
  letI : IsFractionRing R Q := transported
  letI : IsScalarTower R Q L := IsScalarTower.of_algebraMap_eq' rfl
  exact integralClosure.isDedekindDomain R Q L

theorem compactCurve_stalk_isDedekindDomain (x : compactCurve k L) :
    IsDedekindDomain ((compactCurve k L).presheaf.stalk x) := by
  let f := genericMorphism k L
  have hp : Spec.map (CommRingCat.ofHom (chartRingMap k L (AlgEquiv.refl : Q ≃ₐ[k] Q))) ≫
      RationalBase.affine = f := by
    change Spec.map (CommRingCat.ofHom (algebraMap k[X] Q) ≫ CommRingCat.ofHom (algebraMap Q L)) ≫ _ = _
    rw [Spec.map_comp, Category.assoc]; rfl
  have hm : Spec.map (CommRingCat.ofHom (chartRingMap k L σ)) ≫ RationalBase.infinity = f := by
    change Spec.map (CommRingCat.ofHom ((σ).toRingHom.comp (algebraMap k[X] Q)) ≫
      CommRingCat.ofHom (algebraMap Q L)) ≫ _ = _
    rw [Spec.map_comp, Category.assoc, genericPoint_reciprocal]; rfl
  rcases RationalBase.covered (cover k L x) with ⟨y, hy⟩ | ⟨y, hy⟩
  · obtain ⟨z, rfl⟩ := (Katz.NormalizedCurve.affineChart_range _ RationalBase.affine f hp x).mpr ⟨y, hy⟩
    haveI := chart_isDedekindDomain k L (AlgEquiv.refl : Q ≃ₐ[k] Q)
    exact stalk_isDedekindDomain_of_chart _ z
  · obtain ⟨z, rfl⟩ := (Katz.NormalizedCurve.affineChart_range _ RationalBase.infinity f hm x).mpr ⟨y, hy⟩
    haveI := chart_isDedekindDomain k L σ
    exact stalk_isDedekindDomain_of_chart _ z

end Full.CurveModel
