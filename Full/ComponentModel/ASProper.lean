/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.P1Proper

/-! # The Artin–Schreier model is finite over `ℙ¹_O` and proper over `O`

Both overlap squares are localisation pushouts of rings, hence cartesian on schemes; the two
chart algebras are finite (monic equations `W^p − W − F` and `V^p − w^{(p−1)m} V − F♯`), so the
glued projection `asProjection : asModel → ℙ¹_O` is finite (finiteness is local on the target),
and `asStructure = asProjection ≫ P1.structure` is proper, as for the Ree curve in
`Ree/ReeCurveProper.lean`.
-/
noncomputable section
namespace Katz.ComponentModel
open Polynomial Ladic CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct LaurentPolynomial
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable (O : Type) [CommRing O] [Nontrivial O] (p : ℕ) [Fact p.Prime] (m : ℕ) (F : O[X])

/-- `V^p − w^{(p−1)m} V − F♯(w)` is monic in `V` (as `p ≥ 2`). -/
theorem asInfinityPolynomial_monic : (asInfinityPolynomial O p m F).Monic := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  rw [asInfinityPolynomial, sub_sub]
  apply Monic.sub_of_left (monic_X_pow p)
  rw [degree_X_pow]
  exact lt_of_le_of_lt degree_linear_le (by exact_mod_cast hp)

instance asInfinityRing_finite : Module.Finite O[X] (asInfinityRing O p m F) :=
  (AdjoinRoot.powerBasis' (asInfinityPolynomial_monic O p m F)).finite

/-- The overlap over `Spec O[T,T⁻¹]`. -/
def asOverlapProjection : Spec (.of (asOverlapRing O p F)) ⟶ Spec (.of O[T;T⁻¹]) :=
  Spec.map (CommRingCat.ofHom (algebraMap O[T;T⁻¹] (asOverlapRing O p F)))

theorem asAffineProjection_finite : IsFinite (asAffineProjection O p F) := by
  change IsFinite (Spec.map (CommRingCat.ofHom (algebraMap O[X] (asAffineRing O p F))))
  rw [IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.mpr inferInstance

theorem asInfinityProjection_finite : IsFinite (asInfinityProjection O p m F) := by
  change IsFinite (Spec.map (CommRingCat.ofHom (algebraMap O[X] (asInfinityRing O p m F))))
  rw [IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.mpr inferInstance

theorem asAffineOverlap_cartesian :
    IsPullback (asToAffine (O := O) (p := p) (F := F)) (asOverlapProjection O p F)
      (asAffineProjection O p F) (P1.negative O) := by
  letI := (asOpposite O).toAlgebra
  letI : Module O[X] O[T;T⁻¹] := Algebra.toModule
  letI : Algebra (asAffineRing O p F) (asOverlapRing O p F) :=
    (asAffineOverlap (O := O) (p := p) (F := F)).toAlgebra
  letI : Algebra O[X] (asOverlapRing O p F) :=
    ((algebraMap O[T;T⁻¹] (asOverlapRing O p F)).comp (asOpposite O)).toAlgebra
  letI : Module O[X] (asOverlapRing O p F) := Algebra.toModule
  letI : SMul O[X] (asOverlapRing O p F) := Algebra.toSMul
  letI : SMul O[T;T⁻¹] (asOverlapRing O p F) := Algebra.toSMul
  letI : IsScalarTower O[X] O[T;T⁻¹] (asOverlapRing O p F) :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower O[X] (asAffineRing O p F) (asOverlapRing O p F) :=
    IsScalarTower.of_algebraMap_eq' (asAffineOverlap_base (O := O) (p := p) (F := F)).symm
  letI : IsLocalization.Away (X : O[X]) O[T;T⁻¹] := asOpposite_localization O
  letI : IsLocalization
      (Algebra.algebraMapSubmonoid (asAffineRing O p F) (Submonoid.powers (X : O[X])))
      (asOverlapRing O p F) := by
    simpa only [Algebra.algebraMapSubmonoid_powers] using
      asAffineOverlap_localization (O := O) (p := p) (F := F)
  letI : Algebra.IsPushout O[X] (asAffineRing O p F) O[T;T⁻¹] (asOverlapRing O p F) :=
    Algebra.isPushout_of_isLocalization (Submonoid.powers (X : O[X]))
      O[T;T⁻¹] (asAffineRing O p F) (asOverlapRing O p F)
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout O[X] (asAffineRing O p F)
      O[T;T⁻¹] (asOverlapRing O p F))

theorem asInfinityOverlap_cartesian (hF : F.natDegree ≤ p * m) :
    IsPullback (asToInfinity hF) (asOverlapProjection O p F)
      (asInfinityProjection O p m F) (P1.positive O) := by
  letI := (asLaurent O).toAlgebra
  letI : Module O[X] O[T;T⁻¹] := Algebra.toModule
  letI : Algebra (asInfinityRing O p m F) (asOverlapRing O p F) :=
    (asInfinityOverlap hF).toAlgebra
  letI : Algebra O[X] (asOverlapRing O p F) :=
    ((algebraMap O[T;T⁻¹] (asOverlapRing O p F)).comp (asLaurent O)).toAlgebra
  letI : Module O[X] (asOverlapRing O p F) := Algebra.toModule
  letI : SMul O[X] (asOverlapRing O p F) := Algebra.toSMul
  letI : SMul O[T;T⁻¹] (asOverlapRing O p F) := Algebra.toSMul
  letI : IsScalarTower O[X] O[T;T⁻¹] (asOverlapRing O p F) :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower O[X] (asInfinityRing O p m F) (asOverlapRing O p F) :=
    IsScalarTower.of_algebraMap_eq' (asInfinityOverlap_base hF).symm
  letI : IsLocalization.Away (X : O[X]) O[T;T⁻¹] := asLaurent_localization O
  letI : IsLocalization
      (Algebra.algebraMapSubmonoid (asInfinityRing O p m F) (Submonoid.powers (X : O[X])))
      (asOverlapRing O p F) := by
    simpa only [Algebra.algebraMapSubmonoid_powers] using asInfinityOverlap_localization hF
  letI : Algebra.IsPushout O[X] (asInfinityRing O p m F) O[T;T⁻¹] (asOverlapRing O p F) :=
    Algebra.isPushout_of_isLocalization (Submonoid.powers (X : O[X]))
      O[T;T⁻¹] (asInfinityRing O p m F) (asOverlapRing O p F)
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout O[X] (asInfinityRing O p m F)
      O[T;T⁻¹] (asOverlapRing O p F))

theorem asProjection_affine_cartesian (hF : F.natDegree ≤ p * m) :
    IsPullback (asAffineChart O p m F hF) (asAffineProjection O p F)
      (asProjection O p m F hF) (P1.affine O) :=
  binaryGluing_pullback_left asToAffine (asToInfinity hF) (P1.negative O) (P1.positive O)
    (asAffineProjection O p F) (asInfinityProjection O p m F) (asOverlapProjection O p F)
    (asProjection O p m F hF) (asAffineChart_projection O p m F hF)
    (asInfinityChart_projection O p m F hF) (asInfinityOverlap_cartesian O p m F hF)

theorem asProjection_infinity_cartesian (hF : F.natDegree ≤ p * m) :
    IsPullback (asInfinityChart O p m F hF) (asInfinityProjection O p m F)
      (asProjection O p m F hF) (P1.infinity O) :=
  binaryGluing_pullback_right asToAffine (asToInfinity hF) (P1.negative O) (P1.positive O)
    (asAffineProjection O p F) (asInfinityProjection O p m F) (asOverlapProjection O p F)
    (asProjection O p m F hF) (asAffineChart_projection O p m F hF)
    (asInfinityChart_projection O p m F hF) (asAffineOverlap_cartesian O p F)

/-- **`asModel → ℙ¹_O` is finite.** -/
instance asProjection_finite (hF : F.natDegree ≤ p * m) : IsFinite (asProjection O p m F hF) :=
  property_of_binary_pullbacks (@IsFinite) (P1.affine O) (P1.infinity O) (P1.covered O)
    (asProjection O p m F hF) (asAffineChart O p m F hF) (asInfinityChart O p m F hF)
    (asAffineProjection O p F) (asInfinityProjection O p m F)
    (asProjection_affine_cartesian O p m F hF) (asProjection_infinity_cartesian O p m F hF)
    (asAffineProjection_finite O p F) (asInfinityProjection_finite O p m F)

/-- **`asModel → Spec O` is proper.** -/
instance asStructure_proper (hF : F.natDegree ≤ p * m) : IsProper (asStructure O p m F hF) := by
  rw [← asProjection_structure O p m F hF]
  infer_instance

end Katz.ComponentModel

#print axioms Katz.ComponentModel.P1.structure_proper
#print axioms Katz.ComponentModel.asProjection_finite
#print axioms Katz.ComponentModel.asStructure_proper
