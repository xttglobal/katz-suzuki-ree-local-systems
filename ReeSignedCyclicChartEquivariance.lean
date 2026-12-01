/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeSignedFiniteTorsorSpecialization
import ReeSignedFiniteMiedaDiagram
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives

/-! A fully faithful base change on finite étale algebras detects the
isomorphism classes of covers with a specified group action. Applied to
the Henselian integral signed charts, finite torsor classification therefore
supplies the detection used in the equivariance of both restriction maps. -/
noncomputable section
namespace Katz.GaussChartSpecialization
open CategoryTheory AlgebraicGeometry Ladic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

theorem finiteActionClassMap_injective {G R S : Type} [Monoid G] [CommRing R] [CommRing S]
    (F : CommAlgCat.FiniteEtale.{0} R ⥤ CommAlgCat.FiniteEtale.{0} S)
    [F.Faithful] [F.Full] : Function.Injective (finiteActionClassMap (G := G) F) := by
  intro a b
  induction a using Quotient.inductionOn with
  | _ A =>
    induction b using Quotient.inductionOn with
    | _ B =>
      intro h
      obtain ⟨e⟩ := Quotient.exact h
      exact Quotient.sound ⟨(F.mapAction G).preimageIso e⟩

theorem finiteHOnePullback_injective_of_finiteEtale_fullyFaithful
    {R S : Type} [CommRing R] [CommRing S] (q : R →+* S)
    [(finiteEtaleAlong q).Faithful] [(finiteEtaleAlong q).Full]
    {ℓ r : ℕ} [Fact ℓ.Prime] (torsors : FiniteCyclicAffineTorsorRealization ℓ r) :
    Function.Injective (ellAdicFiniteCohomologyPullback (Spec.map (CommRingCat.ofHom q)) ℓ r 1) := by
  intro x y h
  apply torsors.cover_injective R
  apply finiteActionClassMap_injective (finiteEtaleAlong q)
  exact (torsors.pullback q x).symm.trans ((congrArg (torsors.cover S) h).trans (torsors.pullback q y))

end Katz.GaussChartSpecialization

namespace Ree.RationalEquationField
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme Ladic Katz Katz.AnalyticSite Katz.FiniteCoefficients Katz.GaussChartSpecialization Ree.LaurentTower
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option Elab.async false

variable {n : ℕ} (hn : 1 ≤ n) (std : LaurentCompletionTheory) (ℓ : ℕ) [Fact ℓ.Prime]
local notation "m" => signedCompletedChartModels hn std
local notation "k₀" => LaurentTower.Constants n
local notation "L₁" => (reeSignedCompletion hn std).L
local notation "sv" => signedChartCompleteUnit hn (reeSignedCompletion hn std).embed
local notation "P₁" => InfinityChart.gluedCurve n (sv : L₁) (sv).ne_zero
local notation "P₀" => reeResidueProper n k₀
local notation "j₀" => reeResidueOpen n k₀
local notation "d" => algebraicResidueInclusion (D := ReeChartResidue n k₀) j₀
local notation "s" => signedAlgebraicSpecialFibre hn std
local notation "U" => signedAlgebraicChart hn std
local notation "S₀" => signedAlgebraicSpecialMap hn std
local notation "S₁" => signedAlgebraicGenericMap hn std
local notation "f₀" => schemeChartRestriction S₀ ℓ
local notation "f₁" => schemeChartRestriction S₁ ℓ

private theorem finiteHOne_of_trivial_coefficient (P : Scheme.{0}) (p : ℕ) :
    Subsingleton (ellAdicFiniteHOne P p 0) := by
  unfold ellAdicFiniteHOne
  rw [pow_zero]
  let A := AddCommGrpCat.of (ULift.{1} (ZMod 1))
  have h : IsZero A := AddCommGrpCat.isZero_of_subsingleton _
  let F := constantSheaf (ProEt.topology P) Ab.{1}
  letI : Injective (F.obj A) := (F.map_isZero h).injective
  exact Ext.subsingleton_of_injective _ (F.obj A) 0

theorem signedAlgebraicReduction_injective_of_cyclic (h : HenselianFiniteEtaleEquivalence)
    (cyclic : ∀ r : ℕ+, FiniteCyclicAffineTorsorRealization ℓ r) (i : ChartLabels n) (r : ℕ) :
    Function.Injective (ellAdicFiniteCohomologyPullback (signedAlgebraicReduction hn std i) ℓ r 1) := by
  cases r with
  | zero =>
    intro x y _
    exact @Subsingleton.elim (ellAdicFiniteHOne (signedAlgebraicIntegralChart hn std i) ℓ 0)
      (finiteHOne_of_trivial_coefficient _ _) x y
  | succ r =>
    letI := signedFiniteEtaleReduction_equivalence hn std h i
    exact finiteHOnePullback_injective_of_finiteEtale_fullyFaithful (m i).reduce (cyclic ⟨r + 1, Nat.succ_pos r⟩)

/-- The ordinary special comparison gives a left inverse on the simultaneous
chart restriction. Joint detection on the proper residue curve then gives
injectivity at every positive level. -/
theorem signedSpecialRestriction_injective_of_mieda [NeZero (ℓ : k₀)] (r : ℕ+)
    (a : SignedFiniteMiedaDiagram hn std ℓ r) : Function.Injective (f₀ r) := by
  have factor : (fun i : ChartLabels n => s i ≫ d i) = S₀ := by
    funext i
    rw [signedAlgebraicSpecialMap_factor,signedAlgebraicSpecialFibre,Category.assoc]
  have recover (x : ellAdicFiniteHOne P₀ ℓ r) :
      a.cosp (a.hansen (f₀ r x)) = schemeChartRestriction d ℓ r x := by
    have e := finiteChartPullback_comp d s ℓ r x
    rw [factor] at e
    rw [← e]
    exact a.special _
  intro x y h
  have eq := (recover x).symm.trans ((congrArg (fun z => a.cosp (a.hansen z)) h).trans (recover y))
  apply sub_eq_zero.mp
  apply signedResidueAlgebraicCharts_joint (n := n) ℓ r
  intro i
  rw [map_sub, sub_eq_zero]
  exact congrFun eq i

private theorem signedProperOfCyclicChartDetection [NeZero (ℓ : k₀)] [NeZero (ℓ : L₁)]
    (rank : OnePoleArtinSchreierCompactHOne ℓ ℚ_[ℓ]) [∀ r, Finite (ellAdicFiniteHOne P₁ ℓ r)]
    (henselian : HenselianFiniteEtaleEquivalence) (cyclic : ∀ r : ℕ+, FiniteCyclicAffineTorsorRealization ℓ r)
    (detect : ∀ r, Function.Injective (f₀ r)) (image : SignedAlgebraicChartImage hn std ℓ) :
    SignedProperRationalSpecialization hn std ℓ := by
  apply signedProperOfFiniteCharts hn std ℓ rank (schemeChartLevel U ℓ) f₀ f₁
    (schemeChartStep U ℓ) (schemeChartRestriction_step S₀ ℓ) (schemeChartRestriction_step S₁ ℓ) detect image
  exact signedAlgebraicChartEquivariance hn std ℓ
    (fun i r => signedAlgebraicReduction_injective_of_cyclic hn std ℓ henselian cyclic i r)

theorem signedProperOfCyclicChartImage [NeZero (ℓ : k₀)] [NeZero (ℓ : L₁)]
    (rank : OnePoleArtinSchreierCompactHOne ℓ ℚ_[ℓ]) [∀ r, Finite (ellAdicFiniteHOne P₁ ℓ r)]
    (torsors : FiniteHOneTorsorRepresentation ℓ) (henselian : HenselianFiniteEtaleEquivalence)
    (cyclic : ∀ r : ℕ+, FiniteCyclicAffineTorsorRealization ℓ r)
    (image : SignedAlgebraicChartImage hn std ℓ) : SignedProperRationalSpecialization hn std ℓ :=
  signedProperOfCyclicChartDetection hn std ℓ rank henselian cyclic
    (signedAlgebraicSpecialMap_injective_of_torsors hn std ℓ torsors) image

universe u v w

theorem signedProperOfCyclicMiedaDiagram [NeZero (ℓ : k₀)] [NeZero (ℓ : L₁)]
    (rank : OnePoleArtinSchreierCompactHOne ℓ ℚ_[ℓ]) [∀ r, Finite (ellAdicFiniteHOne P₁ ℓ r)]
    (henselian : HenselianFiniteEtaleEquivalence) (cyclic : ∀ r : ℕ+, FiniteCyclicAffineTorsorRealization ℓ r)
    (localization : SmoothFiniteBoundaryLocalization ℓ) (coefficient : FiniteBigEtaleComparison P₀ ℓ)
    (diagram : ∀ r : ℕ+, SignedFiniteMiedaDiagram.{u,v,w} hn std ℓ r) :
    SignedProperRationalSpecialization hn std ℓ := by
  apply signedProperOfCyclicChartDetection hn std ℓ rank henselian cyclic _
    (signedAlgebraicChartImageOfFiniteMieda hn std ℓ localization coefficient diagram)
  intro r
  cases r with
  | zero =>
    haveI := finiteHOne_of_trivial_coefficient P₀ ℓ
    exact fun _ _ _ => Subsingleton.elim _ _
  | succ r =>
    exact signedSpecialRestriction_injective_of_mieda hn std ℓ ⟨r+1, Nat.succ_pos r⟩ (diagram _)

end Ree.RationalEquationField
