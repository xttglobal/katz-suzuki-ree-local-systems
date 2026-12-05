/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeSheetSplitSignedChosen

/-! # The four residue values of the chosen critical splitting

`chosenResidueValues : ChosenResidueValues hn v constants tower ht red p`, from `chosenP₀_generic`
(`chosenP₀ (generic (bR d)) = CM (1 ⊗ d)`), the pair formula
`CM (1 ⊗ (d₁, d₂)) = (fac (1 ⊗ d₁), fac (1 ⊗ d₂))` (`reePairedScalarExtension_tmul`), and the
factor values `fac (1 ⊗ 1) = 1`, `fac (1 ⊗ 0) = 0`, `fac (1 ⊗ gen) = gen`.

Kernel note: an equality between `fac` applied to a term typed `G ⊗[k[X]] A2` (under the letI
algebra) and `fac` applied to a term typed `constantPullback v constants A2` is expensive for the
kernel when it is left implicit in one proof term. The proofs below first prove the bridge
equality in `constantPullback` (no `fac`), then apply `congrArg fac`, then `map_one`/`map_zero`.
-/
noncomputable section
namespace Katz.ComponentModel
open Polynomial Ladic Ree Ree.LaurentTower Ree.ComponentModel Katz.GaussChartSpecialization
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 200000

section Factor

variable {L k : Type} [Field L] [CharP L 3] [Field k] [CharP k 3] (v : Valuation L NNReal)
  (constants : k →+* L)

set_option hygiene false in
local notation "G" => unitGaussCompletion v
set_option hygiene false in
local notation "φ" => polynomialUnitGaussEmbedding v
set_option hygiene false in
local notation "A2" => PrimeASAlgebra 3 (X ^ 2 : k[X])

theorem splitFactor_one :
    letI : Algebra k[X] G := ((φ).comp (Polynomial.mapRingHom constants)).toAlgebra
    criticalGaussianFactor v constants ((1 : G) ⊗ₜ[k[X]] (1 : A2)) = 1 := by
  letI : Algebra k[X] G := ((φ).comp (Polynomial.mapRingHom constants)).toAlgebra
  have e : ((1 : G) ⊗ₜ[k[X]] (1 : A2) : constantPullback v constants A2) =
      (1 : constantPullback v constants A2) :=
    Algebra.TensorProduct.one_def.symm
  exact (congrArg (criticalGaussianFactor v constants) e).trans (map_one _)

theorem splitFactor_zero :
    letI : Algebra k[X] G := ((φ).comp (Polynomial.mapRingHom constants)).toAlgebra
    criticalGaussianFactor v constants ((1 : G) ⊗ₜ[k[X]] (0 : A2)) = 0 := by
  letI : Algebra k[X] G := ((φ).comp (Polynomial.mapRingHom constants)).toAlgebra
  have e : ((1 : G) ⊗ₜ[k[X]] (0 : A2) : constantPullback v constants A2) =
      (0 : constantPullback v constants A2) :=
    TensorProduct.tmul_zero _ _
  exact (congrArg (criticalGaussianFactor v constants) e).trans (map_zero _)

theorem splitFactor_pair (d₁ d₂ : A2) :
    letI : Algebra k[X] G := ((φ).comp (Polynomial.mapRingHom constants)).toAlgebra
    reeCriticalConstantModel v constants ((1 : G) ⊗ₜ[k[X]] ((d₁, d₂) : CriticalResidue k)) =
      (criticalGaussianFactor v constants ((1 : G) ⊗ₜ[k[X]] d₁),
        criticalGaussianFactor v constants ((1 : G) ⊗ₜ[k[X]] d₂)) := by
  letI : Algebra k[X] G := ((φ).comp (Polynomial.mapRingHom constants)).toAlgebra
  exact reePairedScalarExtension_tmul (criticalGaussianFactor v constants) 1 d₁ d₂

end Factor

variable {n : ℕ} (hn : 1 ≤ n)
variable {L k : Type} [Field L] [CharP L 3] [IsAlgClosed L] [Field k] [CharP k 3]
  [Algebra (firstField n) L]
variable (v : Valuation L NNReal) [(firstCoordinateValuation n).HasExtension v]
variable (constants : k →+* L) (tower : Extension n →+* L)
variable (ht : ∀ x : firstField n, tower (x : Extension n) = algebraMap (firstField n) L x)
variable {unit : ∀ x : k, x ≠ 0 → v (constants x) = 1} (red : GaussSectionReduction v constants unit)
variable (p : (FiniteConstants n)ˣ × FiniteConstants n)

/-- **BLOCKED (kernel cost only; not mathematics, not paper input)**: the critical Gaussian factor
sends `1 ⊗ gen` to the generator. This is true by `gaussianScalarExtension_root`, because
`criticalGaussianFactor v c` is by definition
`gaussianScalarExtension (X²) (φ (X²)) (constantGaussPhase v c)`. Measured on 2026-12-04 at
`maxHeartbeats 100000` unless stated otherwise:
* cheap: redefining that body in another file; the well-typedness of the statement
  `gaussianScalarExtension … (constantGaussPhase v c) (1 ⊗ gen) = gen`; and
  `gaussianScalarExtension_root` at `g := algebraMap k[X] G (X²)`, `hg := rfl`;
* kernel timeout: `criticalGaussianFactor v c x = gaussianScalarExtension … (constantGaussPhase v c) x`
  by `rfl` (variable `x`); `gaussianScalarExtension_root … (constantGaussPhase v c)` consumed
  against `criticalGaussianFactor`, still timing out at 1500000 heartbeats (about 450 s);
* a `pp.explicit` diff of the library body of `criticalGaussianFactor` against the same body
  elaborated elsewhere differs only in the auxiliary proof constants
  (`criticalGaussianFactor._proof_1/_2`) inside `UniformSpace.Completion.commRing`.
Downstream theorems take this statement literally as a hypothesis (`chosenResidueValues`).
A hypothesis typed as this `def` costs a kernel timeout when it is converted to the literal
statement, so the def is the documented name and not the hypothesis type. -/
def CriticalFactorGenerator : Prop :=
  letI : Algebra k[X] (unitGaussCompletion v) :=
    ((polynomialUnitGaussEmbedding v).comp (Polynomial.mapRingHom constants)).toAlgebra
  criticalGaussianFactor v constants ((1 : unitGaussCompletion v) ⊗ₜ[k[X]] primeASGenerator 3 (X ^ 2 : k[X])) =
    primeASGenerator 3 (polynomialUnitGaussEmbedding v (X ^ 2))

/-- The closed form of `CriticalFactorGenerator`, over every pair of characteristic-3 fields. It is
BLOCKED by kernel cost only; see `CriticalFactorGenerator`. -/
def CriticalFactorGeneratorAll : Prop :=
  ∀ (L k : Type) [Field L] [CharP L 3] [Field k] [CharP k 3] (v : Valuation L NNReal)
    (constants : k →+* L),
    letI : Algebra k[X] (unitGaussCompletion v) :=
      ((polynomialUnitGaussEmbedding v).comp (Polynomial.mapRingHom constants)).toAlgebra
    criticalGaussianFactor v constants
        ((1 : unitGaussCompletion v) ⊗ₜ[k[X]] primeASGenerator 3 (X ^ 2 : k[X])) =
      primeASGenerator 3 (polynomialUnitGaussEmbedding v (X ^ 2))


/-- The splitting on a residue pair. -/
theorem chosenP₀_residuePair (d₁ d₂ : PrimeASAlgebra 3 (X ^ 2 : k[X])) :
    letI : Algebra k[X] (unitGaussCompletion v) :=
      ((polynomialUnitGaussEmbedding v).comp (Polynomial.mapRingHom constants)).toAlgebra
    chosenP₀ hn v constants tower ht p
        ((canonicalChartModel v constants (geometryCentres hn tower (some p))
          (geometryScales hn v constants tower ht (some p))
          (OriginalLocalFourierProductAlgebra n (tower (originalClusterS n)))
          (ReeChartResidue n k (some p)) unit red
          (originalReeChosenModels hn v constants tower ht (some p))).generic
          (boundedResidue (v := v) (c := constants) (unit := unit) (D := ReeChartResidue n k (some p))
            ((d₁, d₂) : CriticalResidue k))) =
      (criticalGaussianFactor v constants ((1 : unitGaussCompletion v) ⊗ₜ[k[X]] d₁),
        criticalGaussianFactor v constants ((1 : unitGaussCompletion v) ⊗ₜ[k[X]] d₂)) :=
  (chosenP₀_generic hn v constants tower ht red p _).trans (splitFactor_pair v constants d₁ d₂)

set_option hygiene false in
local notation "Pg" d => chosenP₀ hn v constants tower ht p
  ((canonicalChartModel v constants (geometryCentres hn tower (some p))
    (geometryScales hn v constants tower ht (some p))
    (OriginalLocalFourierProductAlgebra n (tower (originalClusterS n)))
    (ReeChartResidue n k (some p)) unit red
    (originalReeChosenModels hn v constants tower ht (some p))).generic
    (boundedResidue (v := v) (c := constants) (unit := unit) (D := ReeChartResidue n k (some p)) d))
set_option hygiene false in
local notation "Bh" => PrimeASAlgebra 3 (polynomialUnitGaussEmbedding v (X ^ 2))
set_option hygiene false in
local notation "gH" => primeASGenerator 3 (polynomialUnitGaussEmbedding v (X ^ 2))
set_option hygiene false in
local notation "gK" => primeASGenerator 3 (X ^ 2 : k[X])

theorem residueValue_10 :
    (Pg (((1 : PrimeASAlgebra 3 (X ^ 2 : k[X])), (0 : PrimeASAlgebra 3 (X ^ 2 : k[X]))) :
      CriticalResidue k)) = ((1 : Bh), (0 : Bh)) :=
  (chosenP₀_residuePair hn v constants tower ht red p _ _).trans
    (congrArg₂ Prod.mk (splitFactor_one v constants) (splitFactor_zero v constants))

theorem residueValue_01 :
    (Pg (((0 : PrimeASAlgebra 3 (X ^ 2 : k[X])), (1 : PrimeASAlgebra 3 (X ^ 2 : k[X]))) :
      CriticalResidue k)) = ((0 : Bh), (1 : Bh)) :=
  (chosenP₀_residuePair hn v constants tower ht red p _ _).trans
    (congrArg₂ Prod.mk (splitFactor_zero v constants) (splitFactor_one v constants))

/-- The `(gen, 0)` value, from the generator value stated literally. -/
theorem residueValue_g0
    (hgen : letI : Algebra k[X] (unitGaussCompletion v) :=
        ((polynomialUnitGaussEmbedding v).comp (Polynomial.mapRingHom constants)).toAlgebra
      criticalGaussianFactor v constants ((1 : unitGaussCompletion v) ⊗ₜ[k[X]] gK) = gH) :
    (Pg ((gK, (0 : PrimeASAlgebra 3 (X ^ 2 : k[X]))) : CriticalResidue k)) = (gH, (0 : Bh)) :=
  (chosenP₀_residuePair hn v constants tower ht red p _ _).trans
    (congrArg₂ Prod.mk hgen (splitFactor_zero v constants))

/-- The `(0, gen)` value, from the generator value stated literally. -/
theorem residueValue_0g
    (hgen : letI : Algebra k[X] (unitGaussCompletion v) :=
        ((polynomialUnitGaussEmbedding v).comp (Polynomial.mapRingHom constants)).toAlgebra
      criticalGaussianFactor v constants ((1 : unitGaussCompletion v) ⊗ₜ[k[X]] gK) = gH) :
    (Pg (((0 : PrimeASAlgebra 3 (X ^ 2 : k[X])), gK) : CriticalResidue k)) = ((0 : Bh), gH) :=
  (chosenP₀_residuePair hn v constants tower ht red p _ _).trans
    (congrArg₂ Prod.mk (splitFactor_zero v constants) hgen)

set_option maxRecDepth 8000 in
/-- **The four residue values**, from the generator value of the factor (stated literally). -/
theorem chosenResidueValues
    (hgen : letI : Algebra k[X] (unitGaussCompletion v) :=
        ((polynomialUnitGaussEmbedding v).comp (Polynomial.mapRingHom constants)).toAlgebra
      criticalGaussianFactor v constants ((1 : unitGaussCompletion v) ⊗ₜ[k[X]] gK) = gH) :
    ChosenResidueValues hn v constants tower ht red p :=
  ⟨residueValue_10 hn v constants tower ht red p, residueValue_01 hn v constants tower ht red p,
    residueValue_g0 hn v constants tower ht red p hgen,
    residueValue_0g hn v constants tower ht red p hgen⟩

end Katz.ComponentModel

#print axioms Katz.ComponentModel.splitFactor_one
#print axioms Katz.ComponentModel.splitFactor_pair
#print axioms Katz.ComponentModel.chosenResidueValues
