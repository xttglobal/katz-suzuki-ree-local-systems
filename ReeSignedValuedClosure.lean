/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeSignedCompletionTheory
import ReeFourierGrossCompletedPoint
import Ree.OriginalLaurentFirstCoordinateComplete
import Ladic.DiscreteValuationPowerNormalization

/-! Choose the valued coefficient field used by the exact signed Ree
charts from the completed algebraic closure of the Laurent field. -/

noncomputable section
namespace Ree.RationalEquationField
open Katz Katz.GaussChartSpecialization Ladic
open scoped LaurentSeries WithZero
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

private abbrev k (n : ℕ) := LaurentTower.Constants n
private abbrev K (n : ℕ) := LaurentTower.Base n
private abbrev E (n : ℕ) := LaurentTower.Extension n
private abbrev A (n : ℕ) := reeLaurentClosure n

def reeSignedChartTowerValue (n : ℕ) : Valuation (E n) NNReal :=
  discreteRealValuation (LaurentTower.valuation n)

def reeSignedChartBaseValue (n : ℕ) : Valuation (K n) NNReal :=
  (reeSignedChartTowerValue n).comap (algebraMap (K n) (E n))

def reeSignedGrossBaseValue {n : ℕ} (hn : 1 ≤ n) : Valuation (K n) NNReal :=
  (reeSignedChartBaseValue n).comap (signedChartCompletedBase hn).symm.toRingHom

theorem reeSignedChartBaseValue_equiv (n : ℕ) :
    (LaurentTower.baseValuation n).IsEquiv (reeSignedChartBaseValue n) := by
  intro x y
  exact ((Valuation.HasExtension.val_map_le_iff
      (LaurentTower.baseValuation n) (LaurentTower.valuation n) x y).symm).trans
    (discreteRealValuation_isEquiv (LaurentTower.valuation n) _ _)

theorem reeSignedGrossBaseValue_equiv {n : ℕ} (hn : 1 ≤ n) :
    (LaurentTower.baseValuation n).IsEquiv (reeSignedGrossBaseValue hn) := by
  intro x y
  let e := signedChartCompletedBase hn
  have h := signedChartCompletedBase_valuationIsEquiv hn (e.symm x) (e.symm y)
  change _ ↔ LaurentTower.baseValuation n (e (e.symm x)) ≤
    LaurentTower.baseValuation n (e (e.symm y)) at h
  rw [e.apply_symm_apply, e.apply_symm_apply] at h
  exact h.symm.trans (reeSignedChartBaseValue_equiv n (e.symm x) (e.symm y))

/-- The algebraic closure in the Laurent inertia definition, completed
at the signed, normalized value. -/
def reeSignedCompletion {n : ℕ} (hn : 1 ≤ n) (std : LaurentCompletionTheory) :
    LaurentAlgebraicCompletion (A := A n) (reeSignedGrossBaseValue hn) :=
  (std.completion (k n) (A n) (reeSignedGrossBaseValue hn)
    (reeSignedGrossBaseValue_equiv hn)).some

variable {n : ℕ} (hn : 1 ≤ n) (std : LaurentCompletionTheory)

instance reeSignedCompletion_charThree : CharP (reeSignedCompletion hn std).L 3 :=
  charP_of_injective_ringHom (reeSignedCompletion hn std).embed.injective 3

theorem reeSignedCompletion_nontrivial : (reeSignedCompletion hn std).v.IsNontrivial := by
  let e := signedChartCompletedBase hn
  let y := e (LaurentTower.quotient n)
  let a := (reeSignedCompletion hn std).embed (algebraMap (K n) (A n) y)
  have hb : 1 < reeSignedChartBaseValue n (LaurentTower.quotient n) :=
    (Valuation.IsEquiv.one_lt_iff_one_lt (reeSignedChartBaseValue_equiv n)).mp (LaurentTower.base_quotient_gt_one n)
  have ha : (reeSignedCompletion hn std).v a = reeSignedChartBaseValue n (LaurentTower.quotient n) := by
    rw [(reeSignedCompletion hn std).onBase]
    change reeSignedChartBaseValue n (e.symm (e (LaurentTower.quotient n))) = _
    rw [e.symm_apply_apply]
  rw [← ha] at hb
  exact ⟨a, (ne_of_gt (zero_lt_one.trans hb)), ne_of_gt hb⟩

abbrev signedCompletedValuedTower : E n →+* (reeSignedCompletion hn std).L :=
  (reeSignedCompletion hn std).embed.comp (signedChartTowerInLaurentClosure hn)

abbrev signedCompletedFirstAlgebra : Algebra (LaurentTower.firstField n) (reeSignedCompletion hn std).L :=
  ((signedCompletedValuedTower hn std).comp (LaurentTower.firstField n).subtype).toAlgebra

theorem signedCompletedValuedTower_firstField (x : LaurentTower.firstField n) :
    letI := signedCompletedFirstAlgebra hn std
    signedCompletedValuedTower hn std (x : E n) = algebraMap (LaurentTower.firstField n) (reeSignedCompletion hn std).L x := rfl

theorem signedCompletedValuedTower_value (x : E n) :
    (reeSignedCompletion hn std).v (signedCompletedValuedTower hn std x) = reeSignedChartTowerValue n x := by
  let e := signedChartCompletedBase hn
  have hbase (z : K n) :
      (reeSignedCompletion hn std).v (signedCompletedValuedTower hn std (algebraMap (K n) (E n) z)) =
        reeSignedChartBaseValue n z := by
    change (reeSignedCompletion hn std).v ((reeSignedCompletion hn std).embed (algebraMap (E n) (A n)
      (signedChartCompletedTower hn (algebraMap (K n) (E n) z)))) = _
    rw [signedChartCompletedTower_base, ← IsScalarTower.algebraMap_apply (K n) (E n) (A n),
      (reeSignedCompletion hn std).onBase]
    change reeSignedChartBaseValue n (e.symm (e z)) = _
    rw [e.symm_apply_apply]
  have h := std.unique (k n) (E n) (reeSignedChartBaseValue n)
    (reeSignedChartBaseValue_equiv n) ((reeSignedCompletion hn std).v.comap (signedCompletedValuedTower hn std))
    (reeSignedChartTowerValue n) hbase (fun _ => rfl)
  exact congrArg (fun v : Valuation (E n) NNReal => v x) h

theorem signedCompletedFirst_hasExtension :
    letI := signedCompletedFirstAlgebra hn std
    (LaurentTower.firstCoordinateValuation n).HasExtension (reeSignedCompletion hn std).v := by
  letI := signedCompletedFirstAlgebra hn std
  constructor
  intro x y
  change LaurentTower.valuation n (x : E n) ≤ LaurentTower.valuation n (y : E n) ↔
    (reeSignedCompletion hn std).v (signedCompletedValuedTower hn std (x : E n)) ≤
      (reeSignedCompletion hn std).v (signedCompletedValuedTower hn std (y : E n))
  rw [signedCompletedValuedTower_value, signedCompletedValuedTower_value]
  exact discreteRealValuation_isEquiv (LaurentTower.valuation n) _ _

/-- Each abstract inertia element acts on this exact completed field. -/
def signedCompletedInertiaLift (g : ReeLaurentAbsoluteGaloisGroup n) : (reeSignedCompletion hn std).L ≃+* (reeSignedCompletion hn std).L :=
  ((reeSignedCompletion hn std).extendsAut g).choose

theorem signedCompletedInertiaLift_extends (g : ReeLaurentAbsoluteGaloisGroup n) (x : A n) :
    signedCompletedInertiaLift hn std g ((reeSignedCompletion hn std).embed x) = (reeSignedCompletion hn std).embed (g x) :=
  ((reeSignedCompletion hn std).extendsAut g).choose_spec.1 x

theorem signedCompletedInertiaLift_isometric (g : ReeLaurentAbsoluteGaloisGroup n) (x : (reeSignedCompletion hn std).L) :
    (reeSignedCompletion hn std).v (signedCompletedInertiaLift hn std g x) = (reeSignedCompletion hn std).v x :=
  ((reeSignedCompletion hn std).extendsAut g).choose_spec.2 x

/-- Coefficient map used by the signed Fourier point. -/
abbrev signedCompletedConstants : k n →+* (reeSignedCompletion hn std).L :=
  letI := signedChartCompleteConstants (reeSignedCompletion hn std).embed
  algebraMap (k n) (reeSignedCompletion hn std).L

private theorem signedLaurentConstants_base (n : ℕ) (x : k n) :
    letI := signedChartLaurentConstants n
    algebraMap (k n) (A n) x = algebraMap (K n) (A n) (algebraMap (k n) (K n) x) := by
  letI := signedChartLaurentConstants n
  change algebraMap (E n) (A n) (geometricConstants n x : E n) = _
  rw [geometricConstants_coe]
  rw [LaurentTower.geometricConstants, RingHom.comp_apply, ← LaurentSeries.algebraMap_apply]
  change algebraMap (E n) (A n) (algebraMap (K n) (E n) (algebraMap (k n) (K n) x)) = _
  exact (IsScalarTower.algebraMap_apply (K n) (E n) (A n) _).symm

theorem signedCompletedConstants_base (x : k n) :
    signedCompletedConstants hn std x =
      (reeSignedCompletion hn std).embed (algebraMap (K n) (A n) (algebraMap (k n) (K n) x)) :=
  congrArg (reeSignedCompletion hn std).embed (signedLaurentConstants_base n x)

theorem signedCompletedConstants_fixed (g : ReeLaurentAbsoluteGaloisGroup n) (x : k n) :
    signedCompletedInertiaLift hn std g (signedCompletedConstants hn std x) =
      signedCompletedConstants hn std x := by
  rw [signedCompletedConstants_base, signedCompletedInertiaLift_extends, g.commutes]

theorem signedCompletedConstants_residue (x : k n) :
    ∃ hx : signedCompletedConstants hn std x ∈ (reeSignedCompletion hn std).v.valuationSubring,
      IsLocalRing.residue (reeSignedCompletion hn std).v.valuationSubring
        ⟨signedCompletedConstants hn std x, hx⟩ = (reeSignedCompletion hn std).residue x := by
  simpa only [signedCompletedConstants_base] using (reeSignedCompletion hn std).residue_onConstants x

theorem signedCompletedConstants_unit (x : k n) (hx : x ≠ 0) :
    (reeSignedCompletion hn std).v (signedCompletedConstants hn std x) = 1 := by
  let f := (signedCompletedConstants hn std).codRestrict (reeSignedCompletion hn std).v.valuationSubring
    (fun x => (signedCompletedConstants_residue hn std x).choose)
  have hu : IsUnit (f x) := ((isUnit_iff_ne_zero).mpr hx).map f
  exact (Valuation.Integers.isUnit_iff_valuation_eq_one (Valuation.integer.integers (reeSignedCompletion hn std).v)).mp hu

def signedCompletedGaussReduction :
    GaussSectionReduction (reeSignedCompletion hn std).v (signedCompletedConstants hn std) (signedCompletedConstants_unit hn std) :=
  gaussSectionReductionOfResidue (reeSignedCompletion hn std).v (signedCompletedConstants hn std)
    (signedCompletedConstants_unit hn std) (reeSignedCompletion hn std).residue (signedCompletedConstants_residue hn std)

end Ree.RationalEquationField
