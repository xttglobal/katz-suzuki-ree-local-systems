/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeBridge
import Full.ComponentModel.ReeAssemblyBuild

/-! # Bridges onto the Ree assembly targets (`ReeAssemblyBuild.lean`)

Over an abstract `C : LaurentAlgebraicCompletion w` with constants `k₀ = Constants n`
(`ReeAssemblyStatement.lean` instantiates `C = reeSignedCompletion hn std`, `M = scaleExponent n`):

* `cuspTarget_bridge`: `(Spec κ ≫ asCuspFibre) ≫ closedFibreInclusion = cuspTarget n C M F hF hred i`
  for `κ = (algebraMap k₀[X] D_i ∘ C) ∘ e`;
* `originAffineTarget_bridge`: `(Spec ρ ≫ asAffineFibreChart) ≫ closedFibreInclusion =
  originAffineTarget n C M F hF hred` for `ρ` agreeing with `originResidueGaussianEquiv.symm` on
  constants, `Z`, `W`;
* `splitSelfTarget_bridge`, `splitOtherTarget_bridge`: the two split reductions behind `factorProj`;
* `*_affineData` forms with `ρ = d.residue`.
-/
noncomputable section
namespace Ree.ComponentModel.Assembly
open Polynomial Ladic CategoryTheory CategoryTheory.Limits AlgebraicGeometry Katz.ComponentModel
  Katz Ree.LaurentTower Katz.FiniteCoefficients Katz.GaussChartSpecialization
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local instance reeBridgeTargetsFactThree : Fact (Nat.Prime 3) := ⟨by decide⟩

variable (n : ℕ)
local notation "k₀" => Ree.LaurentTower.Constants n
local notation "Bk" => QuadraticASCurveAlgebra k₀

variable {A : Type} [Field A] [Algebra (LaurentSeries (Ree.LaurentTower.Constants n)) A]
  {w : Valuation (LaurentSeries (Ree.LaurentTower.Constants n)) NNReal}
  (C : LaurentAlgebraicCompletion (A := A) w)
  (M : ℕ) (F : C.v.valuationSubring[X]) (hF : F.natDegree ≤ 3 * M)
  (hred : F.map (IsLocalRing.residue C.v.valuationSubring) = X ^ 2)

local notation "κ₁" => IsLocalRing.ResidueField C.v.valuationSubring
local notation "incl" => Ree.ChartImage.closedFibreInclusion (asStructure C.v.valuationSubring 3 M F hF)

/-- **Cusp bridge onto `cuspTarget`.** -/
theorem cuspTarget_bridge (hF' : F.natDegree < 3 * M) (i : ChartLabels n)
    (κ : κ₁ →+* ReeChartResidue n k₀ i)
    (hκ : κ = ((algebraMap k₀[X] (ReeChartResidue n k₀ i)).comp Polynomial.C).comp (eC C)) :
    (Spec.map (CommRingCat.ofHom κ) ≫ asCuspFibre M F hF hF') ≫ incl =
      cuspTarget n C M F hF hred i :=
  cusp_bridge C M F hF hred hF' _ κ hκ

/-- **Affine bridge onto `originAffineTarget`.** -/
theorem originAffineTarget_bridge (ρ : asAffineFibreRing F →+* ReeChartResidue n k₀ none)
    (hc : ∀ x, ρ (asAffineFibreConstants F x) =
      (originResidueGaussianEquiv k₀).symm (algebraMap k₀[X] Bk (Polynomial.C (eC C x))))
    (hZ : ρ (algebraMap κ₁[X] (asAffineFibreRing F) X) =
      (originResidueGaussianEquiv k₀).symm (algebraMap k₀[X] Bk X))
    (hW : ρ (primeASGenerator 3 (F.map (IsLocalRing.residue C.v.valuationSubring))) =
      (originResidueGaussianEquiv k₀).symm (primeASGenerator 3 (X ^ 2 : k₀[X]))) :
    (Spec.map (CommRingCat.ofHom ρ) ≫ asAffineFibreChart M F hF) ≫ incl =
      originAffineTarget n C M F hF hred :=
  affine_bridge C M F hF hred ρ (originResidueGaussianEquiv k₀).symm.toAlgHom.toRingHom hc hZ hW

/-- **Split chart, own factor `β`.** -/
theorem splitSelfTarget_bridge (p : (FiniteConstants n)ˣ × FiniteConstants n) (β : Bool)
    (ρ : asAffineFibreRing F →+* ReeChartResidue n k₀ (some p))
    (hc : ∀ x, factorProj n β p (ρ (asAffineFibreConstants F x)) =
      algebraMap k₀[X] Bk (Polynomial.C (eC C x)))
    (hZ : factorProj n β p (ρ (algebraMap κ₁[X] (asAffineFibreRing F) X)) =
      algebraMap k₀[X] Bk X)
    (hW : factorProj n β p (ρ (primeASGenerator 3 (F.map (IsLocalRing.residue C.v.valuationSubring)))) =
      primeASGenerator 3 (X ^ 2 : k₀[X])) :
    Spec.map (CommRingCat.ofHom (factorProj n β p)) ≫
        (Spec.map (CommRingCat.ofHom ρ) ≫ asAffineFibreChart M F hF) ≫ incl =
      splitSelfTarget n C M F hF hred :=
  affine_bridge_comp C M F hF hred (factorProj n β p) ρ (RingHom.id Bk) hc hZ hW

/-- **Split chart, other factor.** -/
theorem splitOtherTarget_bridge (hF' : F.natDegree < 3 * M)
    (p : (FiniteConstants n)ˣ × FiniteConstants n) (β : Bool)
    (κ : κ₁ →+* ReeChartResidue n k₀ (some p))
    (hκ : (factorProj n β p).comp κ = (algebraMap k₀ Bk).comp (eC C)) :
    Spec.map (CommRingCat.ofHom (factorProj n β p)) ≫
        (Spec.map (CommRingCat.ofHom κ) ≫ asCuspFibre M F hF hF') ≫ incl =
      splitOtherTarget n C M F hF hred :=
  cusp_bridge_comp C M F hF hred hF' (factorProj n β p) _ κ hκ

/-! ## `AffineData` forms -/

section Data
variable {B T : Type} [CommRing B] [CommRing T]

theorem originAffineTarget_affineData
    {R : ChartRings C.v.valuationSubring B T (ReeChartResidue n k₀ none)} (d : AffineData R F)
    (hκ : ∀ x, R.κ x =
      (originResidueGaussianEquiv k₀).symm (algebraMap k₀[X] Bk (Polynomial.C (eC C x))))
    (hZ : R.q (d.chartRing (algebraMap C.v.valuationSubring[X] _ X)) =
      (originResidueGaussianEquiv k₀).symm (algebraMap k₀[X] Bk X))
    (hW : R.q (d.chartRing (primeASGenerator 3 F)) =
      (originResidueGaussianEquiv k₀).symm (primeASGenerator 3 (X ^ 2 : k₀[X]))) :
    (Spec.map (CommRingCat.ofHom d.residue) ≫ asAffineFibreChart M F hF) ≫ incl =
      originAffineTarget n C M F hF hred :=
  originAffineTarget_bridge n C M F hF hred d.residue
    (fun x => by rw [AffineData_residue_constants]; exact hκ x)
    (by rw [AffineData_residue_Z]; exact hZ) (by rw [AffineData_residue_W]; exact hW)

theorem splitSelfTarget_affineData (p : (FiniteConstants n)ˣ × FiniteConstants n) (β : Bool)
    {R : ChartRings C.v.valuationSubring B T (ReeChartResidue n k₀ (some p))} (d : AffineData R F)
    (hκ : ∀ x, factorProj n β p (R.κ x) = algebraMap k₀[X] Bk (Polynomial.C (eC C x)))
    (hZ : factorProj n β p (R.q (d.chartRing (algebraMap C.v.valuationSubring[X] _ X))) =
      algebraMap k₀[X] Bk X)
    (hW : factorProj n β p (R.q (d.chartRing (primeASGenerator 3 F))) =
      primeASGenerator 3 (X ^ 2 : k₀[X])) :
    Spec.map (CommRingCat.ofHom (factorProj n β p)) ≫
        (Spec.map (CommRingCat.ofHom d.residue) ≫ asAffineFibreChart M F hF) ≫ incl =
      splitSelfTarget n C M F hF hred :=
  affineData_bridge C M F hF hred (factorProj n β p) d (RingHom.id Bk) hκ hZ hW

end Data

end Ree.ComponentModel.Assembly

#print axioms Ree.ComponentModel.Assembly.cuspTarget_bridge
#print axioms Ree.ComponentModel.Assembly.originAffineTarget_bridge
#print axioms Ree.ComponentModel.Assembly.splitSelfTarget_bridge
#print axioms Ree.ComponentModel.Assembly.splitOtherTarget_bridge
#print axioms Ree.ComponentModel.Assembly.originAffineTarget_affineData
#print axioms Ree.ComponentModel.Assembly.splitSelfTarget_affineData
