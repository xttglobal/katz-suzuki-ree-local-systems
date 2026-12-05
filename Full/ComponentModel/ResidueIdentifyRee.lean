/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ResidueIdentify
import Full.ComponentModel.ReeCriticalCharts
import ReeSignedValuedClosure

/-! # Ree: closed fibres of the component models over the constants field `(LaurentTower.Constants n)`

For any `C : LaurentAlgebraicCompletion w` (residue identification `C.residue : k ≃+* κ`),
`completionResidueEquiv C = C.residue.symm` identifies the closed fibre of any
`asModel C.v.valuationSubring 3 m F` with `F̄ = X²` with `asModel k 3 m (X²)`:
`completionClosedFibreIso C m F hF hred h₂`, with `_inclusion`, `_structure`, `_affineChart`,
`_infinityChart` (chart ring maps `completionAffineReduction`, `completionInfinityReduction`).

Ree (`C = reeSignedCompletion hn std`, `k = LaurentTower.Constants n`), all definitionally
`completionClosedFibreIso (reeSignedCompletion hn std) …`, so the chart lemmas above apply:
* `reeClosedFibreIso hn std m F hF hred h₂`;
* `reeOriginClosedFibreIso hn std s hs hvs h₂` (`F = originModelPhaseO`, `M = scaleExponent n`);
* `reeCriticalClosedFibreIso hn std s h₂ d hred` (sheet data `d : SheetData`).
-/
noncomputable section
namespace Ree.ComponentModel
open Polynomial Ladic CategoryTheory CategoryTheory.Limits AlgebraicGeometry Katz.ComponentModel
  Ree.RationalEquationField Katz Ree.InfinityChart
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

/-! ## Over an abstract Laurent algebraic completion -/

section Completion
variable {k A : Type} [Field k] [Field A] [Algebra (LaurentSeries k) A]
  {w : Valuation (LaurentSeries k) NNReal} (C : LaurentAlgebraicCompletion (A := A) w)

/-- `ResidueField O_L ≃ k`, the inverse of the completion's residue identification. -/
def completionResidueEquiv : IsLocalRing.ResidueField C.v.valuationSubring ≃+* k :=
  C.residue.symm

variable (m : ℕ) (F : C.v.valuationSubring[X]) (hF : F.natDegree ≤ 3 * m)
  (hred : F.map (IsLocalRing.residue C.v.valuationSubring) = X ^ 2)
  (h₂ : (X ^ 2 : k[X]).natDegree ≤ 3 * m)

include hred in
/-- The reduction `F.map (residueMap e) = X²`. -/
theorem completion_square : F.map (residueMap (completionResidueEquiv C)) = X ^ 2 :=
  residueMap_square (completionResidueEquiv C) F hred

include hred in
/-- **Closed fibre ≅ `asModel k 3 m (X²)`** for any integral phase with reduction `X²`. -/
def completionClosedFibreIso :
    asModel k 3 m (X ^ 2) h₂ ≅
      Ree.ChartImage.closedFibre (asStructure C.v.valuationSubring 3 m F hF) :=
  residueIdentifyIso (completionResidueEquiv C) 3 m F hF (X ^ 2) (completion_square C F hred) h₂

include hred in
/-- The affine chart ring map `O[Z][W]/(W³ − W − F) → k[Z][W]/(W³ − W − Z²)`. -/
def completionAffineReduction : asAffineRing C.v.valuationSubring 3 F →+* asAffineRing k 3 (X ^ 2) :=
  asAffineBaseChangeTo (completionResidueEquiv C) 3 F (X ^ 2) (completion_square C F hred)

include hred in
/-- The infinity chart ring map. -/
def completionInfinityReduction :
    asInfinityRing C.v.valuationSubring 3 m F →+* asInfinityRing k 3 m (X ^ 2) :=
  asInfinityBaseChangeTo (completionResidueEquiv C) 3 m F (X ^ 2) (completion_square C F hred)

theorem completionClosedFibreIso_inclusion :
    (completionClosedFibreIso C m F hF hred h₂).hom ≫
        Ree.ChartImage.closedFibreInclusion (asStructure C.v.valuationSubring 3 m F hF) =
      residueIdentifyMap (completionResidueEquiv C) 3 m F hF (X ^ 2) (completion_square C F hred) h₂ :=
  residueIdentifyIso_inclusion _ _ _ _ _ _ _ _

theorem completionClosedFibreIso_structure :
    (completionClosedFibreIso C m F hF hred h₂).hom ≫
        pullback.snd (asStructure C.v.valuationSubring 3 m F hF)
          (Spec.map (CommRingCat.ofHom (IsLocalRing.residue C.v.valuationSubring))) =
      asStructure k 3 m (X ^ 2) h₂ ≫ Spec.map (CommRingCat.ofHom
        (completionResidueEquiv C : IsLocalRing.ResidueField C.v.valuationSubring →+* k)) :=
  residueIdentifyIso_structure _ _ _ _ _ _ _ _

theorem completionClosedFibreIso_affineChart :
    asAffineChart k 3 m (X ^ 2) h₂ ≫ (completionClosedFibreIso C m F hF hred h₂).hom ≫
        Ree.ChartImage.closedFibreInclusion (asStructure C.v.valuationSubring 3 m F hF) =
      Spec.map (CommRingCat.ofHom (completionAffineReduction C F hred)) ≫
        asAffineChart C.v.valuationSubring 3 m F hF :=
  residueIdentifyIso_affineChart _ _ _ _ _ _ _ _

theorem completionClosedFibreIso_infinityChart :
    asInfinityChart k 3 m (X ^ 2) h₂ ≫ (completionClosedFibreIso C m F hF hred h₂).hom ≫
        Ree.ChartImage.closedFibreInclusion (asStructure C.v.valuationSubring 3 m F hF) =
      Spec.map (CommRingCat.ofHom (completionInfinityReduction C m F hred)) ≫
        asInfinityChart C.v.valuationSubring 3 m F hF :=
  residueIdentifyIso_infinityChart _ _ _ _ _ _ _ _

end Completion

variable {n : ℕ} (hn : 1 ≤ n) (std : LaurentCompletionTheory)

set_option hygiene false in
local notation "v₁" => (reeSignedCompletion hn std).v
set_option hygiene false in
local notation "O₁" => (reeSignedCompletion hn std).v.valuationSubring
set_option hygiene false in
local notation "L₁" => (reeSignedCompletion hn std).L

/-- **Ree: closed fibre ≅ `asModel (LaurentTower.Constants n) 3 m (X²)`**, `(LaurentTower.Constants n) = LaurentTower.Constants n`. -/
def reeClosedFibreIso (m : ℕ) (F : O₁[X]) (hF : F.natDegree ≤ 3 * m)
    (hred : F.map (IsLocalRing.residue O₁) = X ^ 2)
    (h₂ : (X ^ 2 : (LaurentTower.Constants n)[X]).natDegree ≤ 3 * m) :
    asModel (LaurentTower.Constants n) 3 m (X ^ 2) h₂ ≅
      Ree.ChartImage.closedFibre (asStructure O₁ 3 m F hF) :=
  completionClosedFibreIso (reeSignedCompletion hn std) m F hF hred h₂

/-! ## The origin and critical components -/

section Components
variable (s : L₁) (hs : s ≠ 0) (hvs : 1 < v₁ s)
  (h₂ : (X ^ 2 : (LaurentTower.Constants n)[X]).natDegree ≤ 3 * scaleExponent n)

/-- **Origin component**: closed fibre of `asModel O₁ 3 M (originModelPhaseO)` ≅
`asModel (LaurentTower.Constants n) 3 M (X²)`. -/
def reeOriginClosedFibreIso :
    asModel (LaurentTower.Constants n) 3 (scaleExponent n) (X ^ 2) h₂ ≅
      Ree.ChartImage.closedFibre (asStructure O₁ 3 (scaleExponent n)
        (originModelPhaseO v₁ n s hs hvs) (originModel_hF v₁ n s hs hvs)) :=
  completionClosedFibreIso (reeSignedCompletion hn std) _ _ _
    (originModelPhaseO_reduce v₁ n s hs hvs) h₂

/-- **Critical sheet**, for sheet data with reduction `X²`. -/
def reeCriticalClosedFibreIso (d : SheetData v₁ n s)
    (hred : d.F.map (IsLocalRing.residue O₁) = X ^ 2) :
    asModel (LaurentTower.Constants n) 3 (scaleExponent n) (X ^ 2) h₂ ≅
      Ree.ChartImage.closedFibre (asStructure O₁ 3 (scaleExponent n) d.F d.hdeg) :=
  completionClosedFibreIso (reeSignedCompletion hn std) _ _ _ hred h₂

end Components

end Ree.ComponentModel

#print axioms Ree.ComponentModel.reeClosedFibreIso
#print axioms Ree.ComponentModel.completionClosedFibreIso_affineChart
#print axioms Ree.ComponentModel.completionClosedFibreIso_infinityChart
#print axioms Ree.ComponentModel.completionClosedFibreIso_structure
#print axioms Ree.ComponentModel.reeOriginClosedFibreIso
#print axioms Ree.ComponentModel.reeCriticalClosedFibreIso
