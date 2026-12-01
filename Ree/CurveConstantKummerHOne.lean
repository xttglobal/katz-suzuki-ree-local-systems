/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CompatibleCyclicKummerCohomology
public import Ladic.AdditiveTorsionTower
public import Ree.CurveKummerHOne

/-! Constant cyclic H¹ on the proper auxiliary curve identifies with the
prime-power torsion of structural multiplicative H¹. The coefficients
use one compatible primitive-root system. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
namespace Ree.InfinityChart
open Ladic
variable {K : Type} [Field K] [CharP K 3] [IsAlgClosed K]
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
attribute [local irreducible] largeProetaleMultiplicativeGroup
  largeProetaleMultiplicativePower gluedCurve gluedStructure

theorem properCubicCoefficientPrimeUnit (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ3 : ℓ ≠ 3) :
    IsUnit (ℓ : K) :=
  isUnit_iff_ne_zero.mpr (CharP.cast_ne_zero_of_ne_of_prime K hℓ hℓ3.symm)

/-- Abbreviation for Mathlib's cohomology, not a substitute group. -/
abbrev properCubicConstantHOne (n : ℕ) (s : K) (hs : s ≠ 0) (ℓ r : ℕ) :=
  Sheaf.H.{1, 1}
    ((constantSheaf (ProEt.topology (gluedCurve n s hs)) Ab.{1}).obj
      (AddCommGrpCat.of (ULift.{1} (ZMod (ℓ ^ r))))) 1

/-- The coefficient isomorphism on the constructed proper curve. -/
def properCubicConstantKummerHOneEquiv
    (n : ℕ) (s : K) (hs : s ≠ 0)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ3 : ℓ ≠ 3) (r : ℕ) :
    properCubicConstantHOne n s hs ℓ r ≃+
      Sheaf.H.{1, 1} (largeProetaleRootsOfUnity (gluedCurve n s hs) (ℓ ^ r)) 1 :=
  compatibleCyclicRootCohomologyEquiv (X := gluedCurve n s hs)
    (gluedStructure n s hs) ℓ hℓ.pos (properCubicCoefficientPrimeUnit (K := K) ℓ hℓ hℓ3) r 1

/-- H¹ of the compatible coefficient map followed by Kummer inclusion. -/
def properCubicConstantKummerHOneMap
    (n : ℕ) (s : K) (hs : s ≠ 0)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ3 : ℓ ≠ 3) (r : ℕ) :=
  compatibleCyclicKummerHOneMap (X := gluedCurve n s hs)
    (gluedStructure n s hs) ℓ hℓ.pos (properCubicCoefficientPrimeUnit (K := K) ℓ hℓ hℓ3) r

theorem properCubicConstantKummerHOneMap_injective
    (n : ℕ) (s : K) (hs : s ≠ 0)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ3 : ℓ ≠ 3) (r : ℕ) :
    Function.Injective (properCubicConstantKummerHOneMap n s hs ℓ hℓ hℓ3 r) :=
  compatibleCyclicKummerHOneMap_injective (X := gluedCurve n s hs)
    (gluedStructure n s hs) ℓ hℓ.pos (properCubicCoefficientPrimeUnit (K := K) ℓ hℓ hℓ3) r
    (primePower_isUnit_globalSections_of_charThree (X := gluedCurve n s hs)
      (gluedStructure n s hs) ℓ hℓ hℓ3 r)
    (gluedCurve_globalUnits_exists_pow n s hs (ℓ ^ r) (pow_pos hℓ.pos r))

theorem properCubicConstantKummerHOneMap_image_iff
    (n : ℕ) (s : K) (hs : s ≠ 0)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ3 : ℓ ≠ 3) (r : ℕ)
    (x : Sheaf.H.{1, 1} (largeProetaleMultiplicativeGroup (gluedCurve n s hs)) 1) :
    (∃ y, properCubicConstantKummerHOneMap n s hs ℓ hℓ hℓ3 r y = x) ↔
      (ℓ ^ r) • x = 0 :=
  compatibleCyclicKummerHOneMap_image_iff (X := gluedCurve n s hs)
    (gluedStructure n s hs) ℓ hℓ.pos (properCubicCoefficientPrimeUnit (K := K) ℓ hℓ hℓ3) r
    (primePower_isUnit_globalSections_of_charThree (X := gluedCurve n s hs)
      (gluedStructure n s hs) ℓ hℓ hℓ3 r) x

theorem properCubicConstantKummerHOneMap_unique_preimage
    (n : ℕ) (s : K) (hs : s ≠ 0)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ3 : ℓ ≠ 3) (r : ℕ)
    (x : Sheaf.H.{1, 1} (largeProetaleMultiplicativeGroup (gluedCurve n s hs)) 1)
    (hx : (ℓ ^ r) • x = 0) :
    ∃! y, properCubicConstantKummerHOneMap n s hs ℓ hℓ hℓ3 r y = x := by
  obtain ⟨y, hy⟩ := (properCubicConstantKummerHOneMap_image_iff n s hs ℓ hℓ hℓ3 r x).mpr hx
  exact ⟨y, hy, fun z hz =>
    properCubicConstantKummerHOneMap_injective n s hs ℓ hℓ hℓ3 r (hz.trans hy.symm)⟩

/-- Every torsion class has its unique constant-coefficient H¹ lift. -/
def properCubicConstantKummerHOneTorsionEquiv
    (n : ℕ) (s : K) (hs : s ≠ 0)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ3 : ℓ ≠ 3) (r : ℕ) :
    properCubicConstantHOne n s hs ℓ r ≃+
      additiveTorsionSubgroup
        (Sheaf.H.{1, 1} (largeProetaleMultiplicativeGroup (gluedCurve n s hs)) 1) (ℓ ^ r) :=
  additiveTorsionImageEquiv (ℓ ^ r)
    (properCubicConstantKummerHOneMap n s hs ℓ hℓ hℓ3 r)
    (properCubicConstantKummerHOneMap_injective n s hs ℓ hℓ hℓ3 r)
    (properCubicConstantKummerHOneMap_image_iff n s hs ℓ hℓ hℓ3 r)

theorem properCubicConstantKummerHOneTorsionEquiv_val
    (n : ℕ) (s : K) (hs : s ≠ 0)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ3 : ℓ ≠ 3) (r : ℕ)
    (x : properCubicConstantHOne n s hs ℓ r) :
    (properCubicConstantKummerHOneTorsionEquiv n s hs ℓ hℓ hℓ3 r x).val =
      properCubicConstantKummerHOneMap n s hs ℓ hℓ hℓ3 r x :=
  additiveTorsionImageEquiv_val (ℓ ^ r)
    (properCubicConstantKummerHOneMap n s hs ℓ hℓ hℓ3 r)
    (properCubicConstantKummerHOneMap_injective n s hs ℓ hℓ hℓ3 r)
    (properCubicConstantKummerHOneMap_image_iff n s hs ℓ hℓ hℓ3 r) x

end Ree.InfinityChart
