/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ActualDualNumberSpecBasicOpenRing
import Mathlib.RingTheory.Localization.NormTrace

/-! Determinant unit norms on structural sections of affine principal
opens. The coefficient map is the structural comap, not a supplied norm
comparison. Localization proves the original norm square on every
principal-open restriction. -/
noncomputable section
namespace Ladic
open AlgebraicGeometry CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (r : R)

abbrev actualFiniteFreeSpecBaseSections :=
  Γ(Spec (CommRingCat.of R), PrimeSpectrum.basicOpen r)
abbrev actualFiniteFreeSpecSourceSections :=
  Γ(Spec (CommRingCat.of S), PrimeSpectrum.basicOpen (algebraMap R S r))

def actualFiniteFreeSpecBasicCoefficientMap :
    actualFiniteFreeSpecBaseSections R r →+* actualFiniteFreeSpecSourceSections R S r :=
  StructureSheaf.comap (algebraMap R S) (PrimeSpectrum.basicOpen r)
    (PrimeSpectrum.basicOpen (algebraMap R S r))
    (PrimeSpectrum.comap_basicOpen (algebraMap R S) r).le

theorem actualFiniteFreeSpecBasicCoefficientMap_comp :
    (actualFiniteFreeSpecBasicCoefficientMap R S r).comp
        (algebraMap R (actualFiniteFreeSpecBaseSections R r)) =
      (algebraMap S (actualFiniteFreeSpecSourceSections R S r)).comp (algebraMap R S) := by
  rw [actualFiniteFreeSpecBasicCoefficientMap, StructureSheaf.comap_basicOpen]
  exact IsLocalization.map_comp
    (S := actualFiniteFreeSpecBaseSections R r)
    (Q := actualFiniteFreeSpecSourceSections R S r)
    (M := Submonoid.powers r) (T := Submonoid.powers (algebraMap R S r))
    (g := algebraMap R S) (Submonoid.powers_le.mpr (Submonoid.mem_powers _))

@[reducible] def actualFiniteFreeSpecBasicAlgebra :
    Algebra (actualFiniteFreeSpecBaseSections R r) (actualFiniteFreeSpecSourceSections R S r) :=
  (actualFiniteFreeSpecBasicCoefficientMap R S r).toAlgebra

@[reducible] def actualFiniteFreeSpecSourceBaseAlgebra :
    Algebra R (actualFiniteFreeSpecSourceSections R S r) :=
  ((algebraMap S (actualFiniteFreeSpecSourceSections R S r)).comp (algebraMap R S)).toAlgebra

def actualFiniteFreeSpecBasicUnitNorm :
    (actualFiniteFreeSpecSourceSections R S r)ˣ →*
      (actualFiniteFreeSpecBaseSections R r)ˣ := by
  letI := actualFiniteFreeSpecBasicAlgebra R S r
  exact Units.map (Algebra.norm (actualFiniteFreeSpecBaseSections R r))

theorem actualFiniteFreeSpecBasicUnitNorm_determinant
    (z : (actualFiniteFreeSpecSourceSections R S r)ˣ) :
    letI := actualFiniteFreeSpecBasicAlgebra R S r
    (actualFiniteFreeSpecBasicUnitNorm R S r z).val =
      LinearMap.det (Algebra.lmul (actualFiniteFreeSpecBaseSections R r)
        (actualFiniteFreeSpecSourceSections R S r) z.val) := rfl

variable [Module.Free R S] [Module.Finite R S]

theorem actualFiniteFreeSpecBasicNorm_generator (z : S) :
    letI := actualFiniteFreeSpecBasicAlgebra R S r
    Algebra.norm (actualFiniteFreeSpecBaseSections R r)
        (algebraMap S (actualFiniteFreeSpecSourceSections R S r) z) =
      algebraMap R (actualFiniteFreeSpecBaseSections R r) (Algebra.norm R z) := by
  letI := actualFiniteFreeSpecBasicAlgebra R S r
  letI := actualFiniteFreeSpecSourceBaseAlgebra R S r
  letI : IsScalarTower R S (actualFiniteFreeSpecSourceSections R S r) :=
    IsScalarTower.of_algebraMap_eq' (R := R) (S := S)
      (A := actualFiniteFreeSpecSourceSections R S r) rfl
  letI : IsScalarTower R (actualFiniteFreeSpecBaseSections R r)
      (actualFiniteFreeSpecSourceSections R S r) :=
    IsScalarTower.of_algebraMap_eq' (R := R)
      (S := actualFiniteFreeSpecBaseSections R r)
      (A := actualFiniteFreeSpecSourceSections R S r)
      (actualFiniteFreeSpecBasicCoefficientMap_comp R S r).symm
  letI : IsLocalization (Algebra.algebraMapSubmonoid S (Submonoid.powers r))
      (actualFiniteFreeSpecSourceSections R S r) := by
    rw [Algebra.algebraMapSubmonoid_powers]
    exact actualSpecStructuralAway S (algebraMap R S r)
  exact Algebra.norm_localization R (Submonoid.powers r) z

theorem actualFiniteFreeSpecBasicUnitNorm_restriction (z : Sˣ) :
    actualFiniteFreeSpecBasicUnitNorm R S r
        (Units.map (algebraMap S (actualFiniteFreeSpecSourceSections R S r)) z) =
      Units.map (algebraMap R (actualFiniteFreeSpecBaseSections R r))
        (Units.map (Algebra.norm R) z) := by
  apply Units.ext
  exact actualFiniteFreeSpecBasicNorm_generator R S r z.val

end Ladic
