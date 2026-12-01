/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AwaySubalgebra
public import Ladic.RationalInversion

@[expose] public noncomputable section

/-! The common base overlap of the two rational charts, inside k(t). -/

namespace Ladic.RationalChartOverlap

variable (k : Type*) [Field k]

abbrev inverseRing := RationalInversion.polynomialRing k

def inverseCoordinate : inverseRing k := RationalInversion.polynomialEquiv k Polynomial.X

theorem inverseCoordinate_coe : (inverseCoordinate k : RatFunc k) = RatFunc.X⁻¹ :=
  RationalInversion.polynomialEquiv_X k

theorem inverseCoordinate_ne_zero : inverseCoordinate k ≠ 0 := by
  intro h
  have := congrArg (fun x : inverseRing k => (x : RatFunc k)) h
  simpa [inverseCoordinate_coe, RatFunc.X_ne_zero] using this

def overlap : Subalgebra (Polynomial k) (RatFunc k) :=
  awaySubalgebra (Polynomial k) (RatFunc k) Polynomial.X Polynomial.X_ne_zero

def inverseOverlap : Subalgebra (inverseRing k) (RatFunc k) :=
  awaySubalgebra (inverseRing k) (RatFunc k) (inverseCoordinate k) (inverseCoordinate_ne_zero k)

instance overlap_localization : IsLocalization.Away (Polynomial.X : Polynomial k) (overlap k) :=
  awaySubalgebra_localization _ _ _ _

theorem overlap_generated :
    (overlap k).restrictScalars k =
      Algebra.adjoin k ({RatFunc.X, RatFunc.X⁻¹} : Set (RatFunc k)) := by
  rw [overlap, awaySubalgebra_eq_adjoin_inv, RatFunc.algebraMap_X]
  rw [Algebra.adjoin_eq_adjoin_union k ({Polynomial.X} : Set (Polynomial k))
    ({RatFunc.X⁻¹} : Set (RatFunc k)) (Polynomial.adjoin_X (R := k))]
  simp only [Set.image_singleton, RatFunc.algebraMap_X, Set.singleton_union]

theorem inverseOverlap_generated :
    (inverseOverlap k).restrictScalars k =
      Algebra.adjoin k ({RatFunc.X, RatFunc.X⁻¹} : Set (RatFunc k)) := by
  rw [inverseOverlap, awaySubalgebra_eq_adjoin_inv]
  change (Algebra.adjoin (inverseRing k) {((inverseCoordinate k : RatFunc k))⁻¹}).restrictScalars k = _
  rw [inverseCoordinate_coe, inv_inv]
  change (Algebra.adjoin (Algebra.adjoin k ({RatFunc.X⁻¹} : Set (RatFunc k)))
    ({RatFunc.X} : Set (RatFunc k))).restrictScalars k = _
  rw [← Algebra.adjoin_union_eq_adjoin_adjoin]
  congr 1
  ext x
  simp [or_comm]

def overlapEquiv : inverseOverlap k ≃+* overlap k :=
  RingEquiv.subringCongr (congrArg Subalgebra.toSubring
    ((inverseOverlap_generated k).trans (overlap_generated k).symm))

instance (priority := 2000) inverseOverlapAlgebra : Algebra (inverseRing k) (overlap k) :=
  ((overlapEquiv k).toRingHom.comp (algebraMap (inverseRing k) (inverseOverlap k))).toAlgebra

instance (priority := 2000) inverseOverlapSMul : SMul (inverseRing k) (overlap k) :=
  (inverseOverlapAlgebra k).toSMul

instance (priority := 2000) inverseOverlapModule : Module (inverseRing k) (overlap k) :=
  Algebra.toModule

instance inverseOverlapTower : IsScalarTower (inverseRing k) (overlap k) (RatFunc k) :=
  IsScalarTower.of_algebraMap_eq' rfl

def overlapAlgEquiv : inverseOverlap k ≃ₐ[inverseRing k] overlap k :=
  { overlapEquiv k with commutes' := fun _ => rfl }

instance overlap_inverse_localization :
    IsLocalization.Away (inverseCoordinate k) (overlap k) := by
  letI : IsLocalization.Away (inverseCoordinate k) (inverseOverlap k) :=
    awaySubalgebra_localization _ _ _ _
  exact IsLocalization.isLocalization_of_algEquiv _ (overlapAlgEquiv k)

theorem overlapEquiv_coe (x : inverseOverlap k) : (overlapEquiv k x : RatFunc k) = x := rfl

end Ladic.RationalChartOverlap
