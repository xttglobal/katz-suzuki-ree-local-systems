/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.QuadraticGluedValuative
import Suzuki.QuadraticGluedFiniteType
import Suzuki.QuadraticGluedNoetherian
import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-! The glued residue curve is proper over the constant field. Both halves
of the valuative criterion come from the coordinate extension over a
valuation ring; quasi-compactness, quasi-separatedness and finite type are
already available. -/

namespace Suzuki

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

variable {K : Type u} [Field K]

theorem quadraticGluedCurveStructureMap_existence (n : ℕ) :
    ValuativeCriterion.Existence (quadraticGluedCurveStructureMap (K := K) n) := by
  intro S
  letI : Algebra K S.R := (Spec.preimage S.i₂).hom.toAlgebra
  letI : Algebra K S.K := ((algebraMap S.R S.K).comp (algebraMap K S.R)).toAlgebra
  haveI : IsScalarTower K S.R S.K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hi₂ : S.i₂ = Spec.map (CommRingCat.ofHom (algebraMap K S.R)) :=
    (Spec.map_preimage S.i₂).symm
  have hi₁ : S.i₁ ≫ quadraticGluedCurveStructureMap (K := K) n =
      Spec.map (CommRingCat.ofHom (algebraMap K S.K)) := by
    rw [S.commSq.w, hi₂, ← Spec.map_comp]
    rfl
  obtain ⟨l, hl₁, hl₂⟩ :=
    quadraticGluedCurve_lift_exists (R := S.R) (F := S.K) (K := K) n S.i₁ hi₁
  exact ⟨⟨⟨l, hl₁, hl₂.trans hi₂.symm⟩⟩⟩

theorem quadraticGluedCurveStructureMap_uniqueness (n : ℕ) :
    ValuativeCriterion.Uniqueness (quadraticGluedCurveStructureMap (K := K) n) := by
  intro S
  letI : Algebra K S.R := (Spec.preimage S.i₂).hom.toAlgebra
  letI : Algebra K S.K := ((algebraMap S.R S.K).comp (algebraMap K S.R)).toAlgebra
  haveI : IsScalarTower K S.R S.K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hi₂ : S.i₂ = Spec.map (CommRingCat.ofHom (algebraMap K S.R)) :=
    (Spec.map_preimage S.i₂).symm
  constructor
  rintro ⟨l₁, hl₁, hl₁'⟩ ⟨l₂, hl₂, hl₂'⟩
  have : l₁ = l₂ :=
    quadraticGluedCurve_lift_unique (R := S.R) (F := S.K) (K := K) n l₁ l₂
      (hl₁'.trans hi₂) (hl₂'.trans hi₂) (hl₁.trans hl₂.symm)
  subst this
  rfl

theorem quadraticGluedCurveStructureMap_valuativeCriterion (n : ℕ) :
    ValuativeCriterion (quadraticGluedCurveStructureMap (K := K) n) :=
  ValuativeCriterion.iff.mpr
    ⟨quadraticGluedCurveStructureMap_existence n, quadraticGluedCurveStructureMap_uniqueness n⟩

theorem quadraticGluedCurveStructureMap_universallyClosed (n : ℕ) :
    UniversallyClosed (quadraticGluedCurveStructureMap (K := K) n) := by
  haveI := quadraticGluedCurveStructureMap_quasiCompact (K := K) n
  exact UniversallyClosed.of_valuativeCriterion _ (quadraticGluedCurveStructureMap_existence n)

theorem quadraticGluedCurveStructureMap_isSeparated (n : ℕ) :
    IsSeparated (quadraticGluedCurveStructureMap (K := K) n) := by
  haveI := quadraticGluedCurveStructureMap_quasiSeparated (K := K) n
  exact IsSeparated.of_valuativeCriterion _ (quadraticGluedCurveStructureMap_uniqueness n)

/-- Row 14: the glued residue curve is proper over the constant field. -/
theorem quadraticGluedCurveStructureMap_isProper (n : ℕ) :
    IsProper (quadraticGluedCurveStructureMap (K := K) n) := by
  haveI := quadraticGluedCurveStructureMap_quasiCompact (K := K) n
  haveI := quadraticGluedCurveStructureMap_quasiSeparated (K := K) n
  haveI := quadraticGluedCurveStructureMap_locallyOfFiniteType (K := K) n
  exact IsProper.of_valuativeCriterion _ (quadraticGluedCurveStructureMap_valuativeCriterion n)

end Suzuki
