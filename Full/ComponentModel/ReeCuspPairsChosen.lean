/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeCuspPairsGeometry
import ReeChosenChartModels
import ReeAlgebraicChartInjection

/-! # The Ree cusp pairs on the chosen chart models

Setting of `ReeChosenChartModels` (general `v, constants, tower, ht`), with a Gauss reduction
`red`. The chart model of chart `i` is
`mdl i = canonicalChartModel v constants (cs i) (rs i) A (ReeChartResidue n k i) unit red (chosen i)`
(as in `signedCompletedChartModels`).

* `reeCriticalCuspChart`: the critical component of label `p` (`criticalSheetData` at
  centre `c_p`, scale `b_p`, with any `z, y` with `z² = s c_p`, `y³ − y = Φ(c_p)`) on a
  chart `i ≠ some p`.
* `reeOriginCuspChart`: the origin component on a critical chart `some p`.

Both give `chart : Spec B_i ⟶ 𝒞_k` with
`Spec (mdl i).generic ≫ chart = Spec ((mdl i).restrict ∘ e⁻¹ ∘ φQ_k) ≫ asAffineChart` and
`Spec (mdl i).reduce ≫ chart = (Spec κ ≫ asCuspFibre) ≫ closedFibreInclusion`, for any residue
constants `κ` with `hκ`.
-/
noncomputable section
namespace Katz.ComponentModel
open Polynomial Ladic CategoryTheory AlgebraicGeometry Katz.GaussChartSpecialization
  Ree Ree.LaurentTower Ree.ComponentModel Ree.ChartImage
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000

variable {n : ℕ} (hn : 1 ≤ n)
variable {L k : Type} [Field L] [CharP L 3] [IsAlgClosed L] [Field k] [CharP k 3]
  [Algebra (firstField n) L]
variable (v : Valuation L NNReal) [(firstCoordinateValuation n).HasExtension v]
variable (constants : k →+* L) (tower : Extension n →+* L)
variable (ht : ∀ x : firstField n, tower (x : Extension n) = algebraMap (firstField n) L x)
variable {unit : ∀ x : k, x ≠ 0 → v (constants x) = 1} (red : GaussSectionReduction v constants unit)

local notation "s" => tower (originalClusterS n)
local notation "Labels" => ((FiniteConstants n)ˣ × FiniteConstants n)
local notation "cs" => geometryCentres hn tower
local notation "rs" => geometryScales hn v constants tower ht
local notation "bs" => geometryCriticalScales hn v constants tower ht
local notation "Aq" => OriginalLocalFourierProductAlgebra n (tower (originalClusterS n))
local notation "O" => v.valuationSubring
local notation "M" => Ree.InfinityChart.scaleExponent n
local notation "chosen" => originalReeChosenModels hn v constants tower ht
local notation "mdl" i => canonicalChartModel v constants (cs i) (rs i) Aq (ReeChartResidue n k i)
  unit red (chosen i)
local notation "hvs" => geometryChart_pole_value v tower ht

instance reeChartResidue_free (i : ChartLabels n) : Module.Free k[X] (ReeChartResidue n k i) := by
  cases i with
  | none => exact inferInstanceAs (Module.Free k[X] (OriginResidue k))
  | some i => exact inferInstanceAs (Module.Free k[X] (CriticalResidue k))

instance reeChartResidue_finite (i : ChartLabels n) : Module.Finite k[X] (ReeChartResidue n k i) := by
  cases i with
  | none => exact inferInstanceAs (Module.Finite k[X] (OriginResidue k))
  | some i => exact inferInstanceAs (Module.Finite k[X] (CriticalResidue k))

instance reeChartResidue_reduced (i : ChartLabels n) : IsReduced (ReeChartResidue n k i) :=
  reeChartResidue_isReduced n k i

/-- **The critical component `p` on a chart `i ≠ some p`.** -/
theorem reeCriticalCuspChart [Infinite L] (p : Labels) (i : ChartLabels n) (hne : i ≠ some p)
    (z y : L) (hcrit : (descentPhase n s).derivative.eval (cs (some p)) = 0)
    (hε : v ((bs p : L) / cs (some p)) ≤ 1) (hz : z ^ 2 = s * cs (some p))
    (hy : y ^ 3 - y = (descentPhase n s).eval (cs (some p)))
    (κ : IsLocalRing.ResidueField O →+* ReeChartResidue n k i)
    (hκ : (mdl i).reduce.comp (boundedConstant (c := constants) (unit := unit)
      (D := ReeChartResidue n k i)) = κ.comp (IsLocalRing.residue O)) :
    ∃ (hs0 : s ≠ 0) (hF' : (criticalSheetData hn (cs (some p)) (bs p) z y hvs
        (reeGeometry_centre_value hn v tower ht p) (reeGeometry_scale_sq hn v constants tower ht p)
        hcrit (geometryCriticalScale_normalized hn v constants tower ht p) hε hz hy).F.natDegree < 3 * M),
    ∃ chart : Spec (CommRingCat.of (boundedConstantPullback v constants unit (ReeChartResidue n k i))) ⟶
        asModel O 3 M _ (criticalSheetData hn (cs (some p)) (bs p) z y hvs
          (reeGeometry_centre_value hn v tower ht p) (reeGeometry_scale_sq hn v constants tower ht p)
          hcrit (geometryCriticalScale_normalized hn v constants tower ht p) hε hz hy).hdeg,
      Spec.map (CommRingCat.ofHom (mdl i).generic) ≫ chart =
        Spec.map (CommRingCat.ofHom
          ((mdl i).restrict.comp ((reeCurveInverse n s hs0).comp
            (sheetAffineMap (criticalSheetData hn (cs (some p)) (bs p) z y hvs
              (reeGeometry_centre_value hn v tower ht p) (reeGeometry_scale_sq hn v constants tower ht p)
              hcrit (geometryCriticalScale_normalized hn v constants tower ht p) hε hz hy))))) ≫
          asAffineChart O 3 M _ (criticalSheetData hn (cs (some p)) (bs p) z y hvs
            (reeGeometry_centre_value hn v tower ht p) (reeGeometry_scale_sq hn v constants tower ht p)
            hcrit (geometryCriticalScale_normalized hn v constants tower ht p) hε hz hy).hdeg ∧
      Spec.map (CommRingCat.ofHom (mdl i).reduce) ≫ chart =
        (Spec.map (CommRingCat.ofHom κ) ≫ asCuspFibre M _
            (criticalSheetData hn (cs (some p)) (bs p) z y hvs
              (reeGeometry_centre_value hn v tower ht p) (reeGeometry_scale_sq hn v constants tower ht p)
              hcrit (geometryCriticalScale_normalized hn v constants tower ht p) hε hz hy).hdeg hF') ≫
          closedFibreInclusion (asStructure O 3 M _
            (criticalSheetData hn (cs (some p)) (bs p) z y hvs
              (reeGeometry_centre_value hn v tower ht p) (reeGeometry_scale_sq hn v constants tower ht p)
              hcrit (geometryCriticalScale_normalized hn v constants tower ht p) hε hz hy).hdeg) := by
  obtain ⟨hΔ, hsep, hbΔ⟩ := reeCriticalPair_hyps hn v constants tower ht p i hne
  exact criticalCuspPair_exists red (chosen i) κ hκ hn (cs (some p)) (bs p) z y hvs
    (reeGeometry_centre_value hn v tower ht p) (reeGeometry_scale_sq hn v constants tower ht p)
    hcrit (geometryCriticalScale_normalized hn v constants tower ht p) hε hz hy hΔ hsep hbΔ

/-- **The origin component on a critical chart `some p`.** -/
theorem reeOriginCuspChart (p : Labels)
    (κ : IsLocalRing.ResidueField O →+* ReeChartResidue n k (some p))
    (hκ : (mdl (some p)).reduce.comp (boundedConstant (c := constants) (unit := unit)
      (D := ReeChartResidue n k (some p))) = κ.comp (IsLocalRing.residue O)) :
    ∃ chart : Spec (CommRingCat.of
          (boundedConstantPullback v constants unit (ReeChartResidue n k (some p)))) ⟶
        asModel O 3 M (originModelPhaseO v n s (originalChartPoleUnit v tower ht).ne_zero hvs)
          (originModelPhase_natDegree_le_three v n s (originalChartPoleUnit v tower ht).ne_zero hvs),
      Spec.map (CommRingCat.ofHom (mdl (some p)).generic) ≫ chart =
        Spec.map (CommRingCat.ofHom
          ((mdl (some p)).restrict.comp ((reeCurveInverse n s (originalChartPoleUnit v tower ht).ne_zero).comp
            (originAffineMap v n s (originalChartPoleUnit v tower ht).ne_zero hvs)))) ≫
          asAffineChart O 3 M _
            (originModelPhase_natDegree_le_three v n s (originalChartPoleUnit v tower ht).ne_zero hvs) ∧
      Spec.map (CommRingCat.ofHom (mdl (some p)).reduce) ≫ chart =
        (Spec.map (CommRingCat.ofHom κ) ≫ asCuspFibre M _
            (originModelPhase_natDegree_le_three v n s (originalChartPoleUnit v tower ht).ne_zero hvs)
            (phase_degree_lt (originModelPhaseO_natDegree_le v n s
              (originalChartPoleUnit v tower ht).ne_zero hvs))) ≫
          closedFibreInclusion (asStructure O 3 M _
            (originModelPhase_natDegree_le_three v n s (originalChartPoleUnit v tower ht).ne_zero hvs)) := by
  obtain ⟨ha, hr⟩ := reeOriginPair_hyps hn v constants tower ht p
  exact originCuspPair_exists red (chosen (some p)) κ hκ (originalChartPoleUnit v tower ht).ne_zero hvs
    ha hr

end Katz.ComponentModel

#print axioms Katz.ComponentModel.reeCriticalCuspChart
#print axioms Katz.ComponentModel.reeOriginCuspChart
