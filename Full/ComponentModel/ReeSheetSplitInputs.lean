/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeSheetSplitCanonical
import Full.ComponentModel.ReeCuspPairsChosen

/-! # Inputs of the split chart of a critical sheet

`SheetSplitInputs red model d β`: for a canonical chart model `model` of a critical chart `some p`
(`D = ReeChartResidue n k (some p) = B × B`, `B = k[X][W]/(W³ − W − X²)`), a sheet `d` and its
factor `β`, the data the split chart needs, over abstract data only:

* a ring isomorphism `P : T ≃+* H × H` (`H = G[W]/(W³ − W − X²)`), diagonal on Gauss scalars;
* `P` on the generic residue elements: `P (g (1 ⊗ e_β)) = (1, 0)`, `P (g (1 ⊗ w_β)) = (gen, 0)`,
  `P (g (1 ⊗ w_{!β})) = (0, gen)` (`e_β`, `w_β`: unit and generator of factor `β`,
  `splitUnit`, `splitGen`); so the own factor `β` is put first;
* the Gaussian package's unit `u` (`‖u − 1‖ < 1`, `u² = 1 + ε X`, `v ε < 1`, `ε ≠ 0`) and gauge
  (`‖gauge‖ < 1`), with `d.ρ = −(d.z ε)`;
* `P (restrict ξ) = (z u, −z u)` (`z = d.z`), `P (restrict (Y ⊗ 1)) = (y, y)` with
  `y = gen + d.y + gauge`;
* `d.F (0) = 0`, `deg d.F < 3 M`.

For the critical chart (`model = chosen (some p)`, `d = reeSheetDataOf … p β`):
`P = (CM ∘ model)` for `β = false`, followed by the swap for `β = true`; `u`, `gauge` from the
package `originalExactCriticalGaussian … p`; `ε = b_p / c_p`
(`reeGeometry_scale_div_centre_lt_one`); `hξ` from `reeCriticalGaussianRestrict_quadratic`
(`z = ±z₀`), `hY` from `reeCriticalGaussianRestrict_cubic`, `hPe/hPp/hPn` from
`gaussianScalarExtension_root` through `reeCriticalConstantModel`.

Planned use (`ReeSheetSplitRee.lean`):

```
theorem sheetSplit_of_inputs (I : SheetSplitInputs red model hs d β) :
    ∃ chart : Spec B ⟶ asModel O 3 M d.F d.hdeg,
      Spec g ≫ chart = Spec restrict ≫ originalGeometryFibreOpen n s hs ≫ sheetGeneric hs d ∧
      Spec π_β ≫ Spec q ≫ chart = Spec π_β ≫ (Spec ρ ≫ asAffineFibreChart) ≫ incl ∧
      Spec π_{!β} ≫ Spec q ≫ chart = Spec π_{!β} ≫ (Spec κ ≫ asCuspFibre) ≫ incl
```
with `ρ` the residue chart (`π_β ∘ ρ`: `Z ↦ X`, `W ↦ gen`, constants `π_β ∘ κ`), and

```
theorem reeSheetSplit_piece_of_inputs (I : SheetSplitInputs red (chosen (some p)) hs
    (reeSheetData hn std p β) β) :
    Nonempty (SplitPiece (signedCompletedChartModels hn std) j₁
      (sheetGeneric sv.ne_zero (reeSheetData hn std p β)) (some p) (factorProj n β p)
      (factorProj n (!β) p) (splitSelfTarget … (reeSheetData_reduce hn std p β))
      (splitOtherTarget … (reeSheetData_reduce hn std p β)))
```
-/
noncomputable section
namespace Katz.ComponentModel
open Polynomial Ladic CategoryTheory AlgebraicGeometry Katz.GaussChartSpecialization
  Ree Ree.LaurentTower Ree.ComponentModel Ree.ChartImage
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 200000

section Residue
variable (n : ℕ) (k : Type) [Field k] (p : (FiniteConstants n)ˣ × FiniteConstants n)

/-- The unit of factor `β` of `D_{some p} = B × B`. -/
def splitUnit : Bool → ReeChartResidue n k (some p)
  | false => ((1, 0) : CriticalResidue k)
  | true => ((0, 1) : CriticalResidue k)

/-- The generator of factor `β` of `D_{some p} = B × B`. -/
def splitGen : Bool → ReeChartResidue n k (some p)
  | false => ((primeASGenerator 3 (X ^ 2 : k[X]), 0) : CriticalResidue k)
  | true => ((0, primeASGenerator 3 (X ^ 2 : k[X])) : CriticalResidue k)

end Residue

variable {L k : Type} [Field L] [CharP L 3] [Field k] [CharP k 3] {v : Valuation L NNReal}
  {c : k →+* L} {unit : ∀ x : k, x ≠ 0 → v (c x) = 1} {a : L} {r : Lˣ} {n : ℕ} {s : L}
  {p : (FiniteConstants n)ˣ × FiniteConstants n}

set_option hygiene false in
local notation "Gs" => unitGaussCompletion v
set_option hygiene false in
local notation "φ" => polynomialUnitGaussEmbedding v
set_option hygiene false in
local notation "Bh" => PrimeASAlgebra 3 (polynomialUnitGaussEmbedding v (X ^ 2))
set_option hygiene false in
local notation "Aq" => OriginalLocalFourierProductAlgebra n s
set_option hygiene false in
local notation "Dp" => ReeChartResidue n k (some p)
set_option hygiene false in
local notation "σ" => algebraMap (unitGaussCompletion v) (PrimeASAlgebra 3 (polynomialUnitGaussEmbedding v (X ^ 2)))
set_option hygiene false in
local notation "gH" => primeASGenerator 3 (polynomialUnitGaussEmbedding v (X ^ 2))
set_option hygiene false in
local notation "mdl" => canonicalChartModel v c a r Aq Dp unit red model
set_option hygiene false in
local notation "bR" => boundedResidue (v := v) (c := c) (unit := unit) (D := Dp)

/-- **The inputs of the split chart** of the sheet `d` on the critical chart model `model`,
own factor `β`. -/
structure SheetSplitInputs (red : GaussSectionReduction v c unit)
    (model : ChartModelEquiv v c a r Aq Dp) (d : SheetData v n s) (β : Bool) where
  /-- The two-sheet splitting of the chart algebra, own factor first. -/
  P : finitePullback v a r Aq ≃+* Bh × Bh
  hP : ∀ x : Gs, P (algebraMap Gs (finitePullback v a r Aq) x) = (σ x, σ x)
  hPe : P ((mdl).generic (bR (splitUnit n k p β))) = (1, 0)
  hPp : P ((mdl).generic (bR (splitGen n k p β))) = (gH, 0)
  hPn : P ((mdl).generic (bR (splitGen n k p (!β)))) = (0, gH)
  /-- `ε = b / c`. -/
  ε : L
  hε : v ε < 1
  hε0 : ε ≠ 0
  /-- The Gaussian package unit. -/
  u : Gsˣ
  hu : ‖(u : Gs) - 1‖ < 1
  hu2 : (u : Gs) ^ 2 = 1 + φ (C ε) * φ X
  /-- The Gaussian package gauge. -/
  gauge : Gs
  hgauge : ‖gauge‖ < 1
  hz : d.z ≠ 0
  hρ : d.ρ = -(d.z * ε)
  hξ : P ((mdl).restrict (reeKummerXi n s)) =
    (σ (φ (C d.z) * (u : Gs)), σ (-(φ (C d.z) * (u : Gs))))
  hY : P ((mdl).restrict (localQuotientCurveY n s ⊗ₜ[L[X]] (1 : OriginalLocalFourierQuadraticAlgebra s))) =
    (gH + σ (φ (C d.y) + gauge), gH + σ (φ (C d.y) + gauge))
  hF0 : d.F.coeff 0 = 0
  hF' : d.F.natDegree < 3 * Ree.InfinityChart.scaleExponent n

end Katz.ComponentModel
