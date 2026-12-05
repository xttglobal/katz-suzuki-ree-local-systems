/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeOriginChart
import Full.ComponentModel.ReeChartsClosed

/-! # The origin affine chart piece (`ReeOriginAffineInput`) from the two constant-model values

* `originChart_exists_of_comp` (generic `v`, `constants`, `model`): the origin chart with its
  `chart_generic` and reduction identities, from the **unapplied** restriction identity
  `model ∘ restrict = (reeOriginConstantModel v constants)⁻¹ ∘ originalOriginPureRestrict` and the
  two constant-model values `hcZ`, `hcW`. The pointwise `hmodel` that `originChart` needs is
  derived here, where `model` is a variable.
* `reeOriginAffineInput_of_values`: `ReeOriginAffineInput hn std` from `hcZ`, `hcW`, by the
  generic lemma at the signed completion, the chosen origin model and
  `originalReeChosenOriginRestriction`; the residue identification is `completionResidueEquiv`.

**Why the generic detour.** The chosen origin model and the constant model are defined through a
cast along a phase equation. When the kernel has to compare two non-identical applications of such
a map to an element, it reduces the map and decides the phase equation by computation, which does
not finish (`HYPOTHESES.md` §4, `Full/Mathlib/KernelBridge.lean`). Here no such comparison occurs at the
concrete instance: the concrete restriction identity enters only as an equality of ring
homomorphisms (an unapplied comparison), the pointwise form is derived generically, and the
remaining fields are equalities of scheme morphisms. The whole file checks in seconds.
-/

noncomputable section
namespace Ree.ComponentModel.OriginChart
open Polynomial Ladic CategoryTheory AlgebraicGeometry Katz.GaussChartSpecialization
  Katz.ComponentModel Katz.ComponentModel.OriginAffine Ree.LaurentTower Ree.InfinityChart Ree
open scoped TensorProduct
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency true
set_option Elab.async false
set_option quotPrecheck false
set_option hygiene false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 200000

local instance originAffinePieceGenFactThree : Fact (Nat.Prime 3) := ⟨by decide⟩

section Generic
variable {L k : Type} [Field L] [CharP L 3] [Field k] [CharP k 3]
variable (v : Valuation L NNReal) (n : ℕ) (sv : Lˣ) (hvs : 1 < v (sv : L))
variable (constants : k →+* L) (unit : ∀ x : k, x ≠ 0 → v (constants x) = 1)
  (red : GaussSectionReduction v constants unit) (c : L) (r : Lˣ)

local notation "s" => (sv : L)
local notation "G" => unitGaussCompletion v
local notation "φ" => polynomialUnitGaussEmbedding v
local notation "O" => v.valuationSubring
local notation "M" => scaleExponent n
local notation "Dk" => ReeChartResidue n k none
local notation "AC" => PrimeASAlgebra 3 (X : k[X])
local notation "AQ" => QuadraticKummerAlgebra (X : k[X])
local notation "Aorig" => OriginalLocalFourierProductAlgebra n s
local notation "Bc" => boundedConstantPullback v constants unit Dk
local notation "F₀" => originModelPhaseO v n s sv.ne_zero hvs
local notation "hF₀" => originModel_hF v n s sv.ne_zero hvs

variable (model : ChartModelEquiv v constants c r Aorig Dk)

local notation "mdl" => canonicalChartModel v constants c r Aorig Dk unit red model

/-- **The origin chart from the unapplied restriction identity.** The pointwise `hmodel` of
`originChart` is derived here, where `model` is a variable, so an instance at a concrete chosen
model only has to match the composite identity `hcomp` (an equality of ring homomorphisms). -/
theorem originChart_exists_of_comp
    (hcomp : model.toRingEquiv.toRingHom.comp (mdl).restrict =
      (reeOriginConstantModel v constants).symm.toRingEquiv.toRingHom.comp
        (originalOriginPureRestrict v n sv hvs))
    (hcZ : reeOriginConstantModel v constants
        (cR (v := v) (c := constants) (D := OriginResidue k)
          ((1 : AC) ⊗ₜ[k[X]] quadraticKummerGenerator (X : k[X]))) =
      (1 : PrimeASAlgebra 3 (φ X)) ⊗ₜ[G] quadraticKummerGenerator (φ X))
    (hcW : reeOriginConstantModel v constants
        (cR (v := v) (c := constants) (D := OriginResidue k)
          (primeASGenerator 3 (X : k[X]) ⊗ₜ[k[X]] (1 : AQ))) =
      primeASGenerator 3 (φ X) ⊗ₜ[G] (1 : QuadraticKummerAlgebra (φ X)))
    (e : IsLocalRing.ResidueField v.valuationSubring ≃+* k)
    (he : ∀ x : k, ∃ hx : constants x ∈ v.valuationSubring,
      IsLocalRing.residue v.valuationSubring ⟨constants x, hx⟩ = e.symm x) :
    ∃ chart : Spec (CommRingCat.of Bc) ⟶ asModel O 3 M F₀ hF₀,
      Spec.map (CommRingCat.ofHom (mdl).generic) ≫ chart =
        Spec.map (CommRingCat.ofHom (mdl).restrict) ≫ originalGeometryFibreOpen n s sv.ne_zero ≫
          originGeneric v n s sv.ne_zero hvs ∧
      Spec.map (CommRingCat.ofHom (mdl).reduce) ≫ chart =
        Spec.map (CommRingCat.ofHom ((originResidueGaussianEquiv k).symm.toAlgHom.toRingHom.comp
          (asAffineBaseChangeTo e 3 F₀ (X ^ 2) (originPhase_square v n sv hvs e)))) ≫
          asAffineChart O 3 M F₀ hF₀ :=
  ⟨originChart v n sv hvs constants unit red c r model (fun x => RingHom.congr_fun hcomp x) hcZ hcW,
    originChart_generic v n sv hvs constants unit red c r model (fun x => RingHom.congr_fun hcomp x)
      hcZ hcW,
    originChart_reduce v n sv hvs constants unit red c r model (fun x => RingHom.congr_fun hcomp x)
      hcZ hcW e he⟩

end Generic

end Ree.ComponentModel.OriginChart

namespace Ree.RationalEquationField
open Polynomial CategoryTheory AlgebraicGeometry Ladic Katz Katz.GaussChartSpecialization
  Ree.LaurentTower Katz.ComponentModel Ree.ComponentModel Katz.ComponentModel.OriginAffine
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 6500
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 150000
set_option Elab.async false
set_option hygiene false

local instance originAffinePieceFactThree : Fact (Nat.Prime 3) := ⟨by decide⟩

variable {n : ℕ} (hn : 1 ≤ n) (std : LaurentCompletionTheory)

local notation "L₁" => (reeSignedCompletion hn std).L
local notation "v₁" => (reeSignedCompletion hn std).v
local notation "c₀" => signedCompletedConstants hn std
local notation "γ" => signedCompletedValuedTower hn std
local notation "ht" => signedCompletedValuedTower_firstField hn std

local instance originAffinePieceGround : Algebra (LaurentTower.firstField n) L₁ :=
  signedCompletedFirstAlgebra hn std
local instance originAffinePieceGroundVal :
    (LaurentTower.firstCoordinateValuation n).HasExtension v₁ :=
  signedCompletedFirst_hasExtension hn std

/-- **The origin affine chart piece** from the two constant-model values `hcZ`, `hcW`
(chart pole `originalChartPoleUnit`, whose value is the signed unit's). -/
theorem reeOriginAffineInput_of_values
    (hcZ : reeOriginConstantModel (reeSignedCompletion hn std).v (signedCompletedConstants hn std)
        (Katz.ComponentModel.OriginAffine.cR (v := (reeSignedCompletion hn std).v)
          (c := signedCompletedConstants hn std) (D := OriginResidue (Ree.LaurentTower.Constants n))
          ((1 : PrimeASAlgebra 3 (X : (Ree.LaurentTower.Constants n)[X])) ⊗ₜ[(Ree.LaurentTower.Constants n)[X]]
            quadraticKummerGenerator (X : (Ree.LaurentTower.Constants n)[X]))) =
      (1 : PrimeASAlgebra 3 (polynomialUnitGaussEmbedding (reeSignedCompletion hn std).v X)) ⊗ₜ[unitGaussCompletion (reeSignedCompletion hn std).v]
        quadraticKummerGenerator (polynomialUnitGaussEmbedding (reeSignedCompletion hn std).v X))
    (hcW : reeOriginConstantModel (reeSignedCompletion hn std).v (signedCompletedConstants hn std)
        (Katz.ComponentModel.OriginAffine.cR (v := (reeSignedCompletion hn std).v)
          (c := signedCompletedConstants hn std) (D := OriginResidue (Ree.LaurentTower.Constants n))
          (primeASGenerator 3 (X : (Ree.LaurentTower.Constants n)[X]) ⊗ₜ[(Ree.LaurentTower.Constants n)[X]]
            (1 : QuadraticKummerAlgebra (X : (Ree.LaurentTower.Constants n)[X])))) =
      primeASGenerator 3 (polynomialUnitGaussEmbedding (reeSignedCompletion hn std).v X) ⊗ₜ[unitGaussCompletion (reeSignedCompletion hn std).v]
        (1 : QuadraticKummerAlgebra (polynomialUnitGaussEmbedding (reeSignedCompletion hn std).v X))) :
    ReeOriginAffineInput hn std := by
  obtain ⟨chart, hg, hr⟩ := Ree.ComponentModel.OriginChart.originChart_exists_of_comp v₁ n
    (originalChartPoleUnit v₁ γ ht) (geometryChart_pole_value v₁ γ ht) c₀
    (signedCompletedConstants_unit hn std) (signedCompletedGaussReduction hn std)
    (geometryCentres hn γ none) (geometryScales hn v₁ c₀ γ ht none)
    (originalReeChosenModels hn v₁ c₀ γ ht none)
    (originalReeChosenOriginRestriction hn v₁ c₀ γ ht) hcZ hcW
    (completionResidueEquiv (reeSignedCompletion hn std)) (fun x => by
      obtain ⟨hx, h⟩ := signedCompletedConstants_residue hn std x
      exact ⟨hx, h⟩)
  exact ⟨⟨chart, hg, hr⟩⟩

end Ree.RationalEquationField

#print axioms Ree.ComponentModel.OriginChart.originChart_exists_of_comp
#print axioms Ree.RationalEquationField.reeOriginAffineInput_of_values
