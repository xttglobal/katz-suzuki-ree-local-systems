/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeAssemblyBuild
import Full.ComponentModel.ReeCriticalGeneric
import Full.ComponentModel.ReeOriginGlue
import Full.ComponentModel.GlueReeInstance
import Full.ReeChartImageModel.SignedBase

/-! # Ree assembly: the chart inputs consumed by the assembly

These are the exact statements the Ree assembly takes from the chart modules. Everything
else (`ν`, the residue side, properness, Henselian base, the generic maps) is proved. The
statements themselves are proved by `reeCharts_of_inputs` (`ReeChartsClosed.lean`).

Generic shapes (`ReeAssemblyBuild.lean`, namespace `Ree.ComponentModel.Assembly`):
* `ChartPiece mm j₁ generic i target`: `chart : Spec B_i ⟶ 𝒞`,
  `chart_generic : Spec g_i ≫ chart = Spec restrict_i ≫ j₁ ≫ generic`,
  `reduce : Spec q_i ≫ chart = target`;
* `SplitPiece mm j₁ generic i projSelf projOther targetSelf targetOther`: `chart`, `chart_generic`,
  `reduce_self : Spec projSelf ≫ Spec q_i ≫ chart = targetSelf`, `reduce_other` likewise.

Targets, over an abstract `C : LaurentAlgebraicCompletion w` with constants `k₀ = Constants n`
(`𝒞 = asModel O 3 M F hF`, `F̄ = X²`):
* `originAffineTarget n C M F hF hred = Spec (originResidueGaussianEquiv.symm ∘ completionAffineReduction)
  ≫ asAffineChart`;
* `cuspTarget n C M F hF hred i = Spec ((k₀[X] → D_i) ∘ C ∘ cuspReduction) ≫ asInfinityChart`
  (`cuspReduction = (w, V) ↦ (0, 0)` after reduction);
* `splitSelfTarget = Spec (completionAffineReduction) ≫ asAffineChart`,
  `splitOtherTarget = Spec ((k₀ → B) ∘ cuspReduction) ≫ asInfinityChart`;
* `factorProj n β p : D_{some p} = B × B → B` (`false ↦ fst`, `true ↦ snd`).

The Props instantiate `mm := signedCompletedChartModels hn std`, `C := reeSignedCompletion hn std`:
* `ReeOriginCharts hn std`;
* `ReeSheetCharts hn std p β`.
-/
noncomputable section
namespace Ree.RationalEquationField
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic Katz
  Katz.FiniteCoefficients Katz.GaussChartSpecialization Ree.LaurentTower Ree.ChartImage
  Katz.ComponentModel Ree.ComponentModel Ree.ComponentModel.Assembly Ree.InfinityChart
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6500
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
set_option Elab.async false

variable {n : ℕ} (hn : 1 ≤ n) (std : LaurentCompletionTheory)
local notation "L₁" => (reeSignedCompletion hn std).L
local notation "v₁" => (reeSignedCompletion hn std).v
local notation "sv" => signedChartCompleteUnit hn (reeSignedCompletion hn std).embed
local notation "m" => signedCompletedChartModels hn std
local notation "j₁" => originalGeometryFibreOpen n (sv : L₁) (sv).ne_zero

/-- The origin pole `1 < v₁ s`. -/
theorem reeOriginPole : 1 < v₁ (sv : L₁) := by
  letI := signedCompletedFirstAlgebra hn std
  letI := signedCompletedFirst_hasExtension hn std
  exact geometryChart_pole_value v₁ (signedCompletedValuedTower hn std)
    (signedCompletedValuedTower_firstField hn std)

/-- **Chart input, origin component**: the origin affine chart piece and a cusp piece on every
critical chart, for the origin generic map. -/
def ReeOriginCharts : Prop :=
  Nonempty (ChartPiece m j₁ (originGeneric v₁ n (sv : L₁) (sv).ne_zero (reeOriginPole hn std)) none
      (originAffineTarget n (reeSignedCompletion hn std) (scaleExponent n) _
        (originModel_hF v₁ n (sv : L₁) (sv).ne_zero (reeOriginPole hn std))
        (originModelPhaseO_reduce v₁ n (sv : L₁) (sv).ne_zero (reeOriginPole hn std)))) ∧
    ∀ p, Nonempty (ChartPiece m j₁
      (originGeneric v₁ n (sv : L₁) (sv).ne_zero (reeOriginPole hn std)) (some p)
      (cuspTarget n (reeSignedCompletion hn std) (scaleExponent n) _
        (originModel_hF v₁ n (sv : L₁) (sv).ne_zero (reeOriginPole hn std))
        (originModelPhaseO_reduce v₁ n (sv : L₁) (sv).ne_zero (reeOriginPole hn std)) (some p)))

/-- **Chart input, critical sheet `(p, β)`**: sheet data with reduction `X²`, a cusp piece on every
chart `i ≠ some p`, and the split piece on `some p` (affine on factor `β`, cusp on `!β`). -/
def ReeSheetCharts (p : (FiniteConstants n)ˣ × FiniteConstants n) (β : Bool) : Prop :=
  ∃ (d : SheetData v₁ n (sv : L₁))
    (hred : d.F.map (IsLocalRing.residue (reeSignedCompletion hn std).v.valuationSubring) = X ^ 2),
    (∀ i, i ≠ some p → Nonempty (ChartPiece m j₁ (sheetGeneric (sv).ne_zero d) i
      (cuspTarget n (reeSignedCompletion hn std) (scaleExponent n) d.F d.hdeg hred i))) ∧
    Nonempty (SplitPiece m j₁ (sheetGeneric (sv).ne_zero d) (some p)
      (factorProj n β p) (factorProj n (!β) p)
      (splitSelfTarget n (reeSignedCompletion hn std) (scaleExponent n) d.F d.hdeg hred)
      (splitOtherTarget n (reeSignedCompletion hn std) (scaleExponent n) d.F d.hdeg hred))

end Ree.RationalEquationField

#print axioms Ree.RationalEquationField.reeOriginPole
