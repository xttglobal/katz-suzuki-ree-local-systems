/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.QuadraticOverlapRings
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Localization.Module
import Mathlib.LinearAlgebra.Basis.Defs

/-! Laurent coordinates on the principal overlap of the Suzuki quadratic
residue curve. The basis is obtained from its monic quadratic presentation and
localization, not from a dimension assumption. -/

noncomputable section
namespace Suzuki
open Polynomial LaurentPolynomial
variable {K : Type} [Field K] (n : ℕ)

def quadraticAffineBasisTwo :
    Module.Basis (Fin 2) K[X] (ASAlgebra (quadraticASPolynomial (K := K) n)) :=
  (asPowerBasis (quadraticASPolynomial (K := K) n)).basis.reindex
    (finCongr (asPowerBasis_dim _))

theorem quadraticAffineBasisTwo_zero :
    quadraticAffineBasisTwo (K := K) n 0 = 1 := by
  rw [quadraticAffineBasisTwo, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  change asGenerator (quadraticASPolynomial (K := K) n) ^ 0 = 1
  exact pow_zero _

theorem quadraticAffineBasisTwo_one :
    quadraticAffineBasisTwo (K := K) n 1 = quadraticASV (K := K) n := by
  rw [quadraticAffineBasisTwo, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  change asGenerator (quadraticASPolynomial (K := K) n) ^ 1 = _
  exact pow_one _

lemma quadraticLaurentBaseUnits (s : Submonoid.powers (X : K[X])) :
    IsUnit (algebraMap K[X] (QuadraticAffineOverlap K n) s) := by
  obtain ⟨m, hm⟩ := s.property
  rw [← hm, map_pow]
  have hU := IsLocalization.Away.algebraMap_isUnit
    (S := QuadraticAffineOverlap K n) (quadraticASU (K := K) n)
  change IsUnit (algebraMap K[X] (QuadraticAffineOverlap K n) X) at hU
  exact hU.pow m

def quadraticLaurentBaseMap : LaurentPolynomial K →+* QuadraticAffineOverlap K n :=
  IsLocalization.lift (M := Submonoid.powers (X : K[X])) (quadraticLaurentBaseUnits (K := K) n)

instance quadraticLaurentAlgebra : Algebra (LaurentPolynomial K) (QuadraticAffineOverlap K n) :=
  (quadraticLaurentBaseMap (K := K) n).toAlgebra

instance quadraticPolynomialLaurentTower :
    IsScalarTower K[X] (LaurentPolynomial K) (QuadraticAffineOverlap K n) :=
  IsScalarTower.of_algebraMap_eq fun a => (IsLocalization.lift_eq _ a).symm

instance quadraticConstantsLaurentTower :
    IsScalarTower K (LaurentPolynomial K) (QuadraticAffineOverlap K n) := by
  apply IsScalarTower.of_algebraMap_eq
  intro a
  have h : algebraMap K (LaurentPolynomial K) a =
      algebraMap K[X] (LaurentPolynomial K) (C a) := by
    rw [LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_C]
    simp only [LaurentPolynomial.algebraMap_apply, Algebra.algebraMap_self_apply]
  rw [h, ← IsScalarTower.algebraMap_apply K[X] (LaurentPolynomial K)
    (QuadraticAffineOverlap K n)]
  exact IsScalarTower.algebraMap_apply K K[X] (QuadraticAffineOverlap K n) a

instance quadraticOverlapLocalizedBase :
    IsLocalization (Algebra.algebraMapSubmonoid
      (ASAlgebra (quadraticASPolynomial (K := K) n)) (Submonoid.powers (X : K[X])))
      (QuadraticAffineOverlap K n) := by
  change IsLocalization ((Submonoid.powers (X : K[X])).map
    (algebraMap K[X] (ASAlgebra (quadraticASPolynomial (K := K) n)))) _
  rw [Submonoid.map_powers]
  exact inferInstanceAs (IsLocalization (Submonoid.powers (quadraticASU (K := K) n))
    (QuadraticAffineOverlap K n))

def quadraticLaurentBasisTwo :
    Module.Basis (Fin 2) (LaurentPolynomial K) (QuadraticAffineOverlap K n) :=
  (quadraticAffineBasisTwo (K := K) n).localizationLocalization
    (LaurentPolynomial K) (Submonoid.powers (X : K[X])) (QuadraticAffineOverlap K n)

theorem quadraticLaurentBasisTwo_zero :
    quadraticLaurentBasisTwo (K := K) n 0 = 1 := by
  rw [quadraticLaurentBasisTwo, Module.Basis.localizationLocalization_apply,
    quadraticAffineBasisTwo_zero, map_one]

theorem quadraticLaurentBasisTwo_one :
    quadraticLaurentBasisTwo (K := K) n 1 = quadraticAffineOverlapV (K := K) n := by
  rw [quadraticLaurentBasisTwo, Module.Basis.localizationLocalization_apply,
    quadraticAffineBasisTwo_one]
  rfl

theorem quadraticLaurentBasisTwo_repr_affine
    (x : ASAlgebra (quadraticASPolynomial (K := K) n)) (i : Fin 2) :
    (quadraticLaurentBasisTwo (K := K) n).repr (algebraMap _ (QuadraticAffineOverlap K n) x) i =
      ((quadraticAffineBasisTwo (K := K) n).repr x i).toLaurent :=
  (quadraticAffineBasisTwo (K := K) n).localizationLocalization_repr_algebraMap _ _ _ x i

end Suzuki
