/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeAlgebraicProperSpecialization
import FiniteMiedaRestrictionTransport
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives

/-! Mieda's finite-level diagram on the signed Ree charts. The morphisms
of schemes, the coefficient groups on those schemes, the residual compact
class and its forget-supports map are fixed. The three classical adic groups
and their comparison and transfer maps are supplied explicitly. The diagram
refers to the open immersion of the entire disjoint union, so it produces
one proper class with the prescribed restrictions on every chart. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
open AlgebraicGeometry.Scheme Ladic Katz Katz.AnalyticSite Katz.FiniteCoefficients
open Katz.GaussChartSpecialization Ree.LaurentTower
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5500
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 130000
set_option Elab.async false
universe u v w

variable {n : ℕ} (hn : 1 ≤ n) (std : LaurentCompletionTheory) (ℓ : ℕ) [Fact ℓ.Prime]
local notation "k₀" => LaurentTower.Constants n
local notation "sv" => signedChartCompleteUnit hn (reeSignedCompletion hn std).embed
local notation "P₁" => InfinityChart.gluedCurve n (sv : (reeSignedCompletion hn std).L) (sv).ne_zero
local notation "P₀" => reeResidueProper n k₀
local notation "j₀" => reeResidueOpen n k₀
local notation "D₀" => fun i : ChartLabels n => Spec (CommRingCat.of (ReeChartResidue n k₀ i))
local notation "T₁" => signedAlgebraicChart hn std
local notation "d" => algebraicResidueInclusion (D := ReeChartResidue n k₀) j₀
local notation "s" => signedAlgebraicSpecialFibre hn std
local notation "g" => signedAlgebraicGenericMap hn std

/-- At the positive level r, the three group objects stand for H¹ of the
analytic chart union, H¹ of the proper analytic curve, and H¹ with compact
supports of the chart union. The equations are the generic and ordinary
special comparison squares and the finite-coefficient transfer identity in
the proof of Mieda's Theorem 2.8 for the identity on the special fibre. -/
structure FiniteAdicRestrictionDiagram
    {I : Type} {D T : I → Scheme.{0}} {X Y P : Scheme.{0}}
    (j : X ⟶ Y) [Mono j] (ds : ∀ i, D i ⟶ Y)
    (sp : ∀ i, T i ⟶ D i) (gen : ∀ i, T i ⟶ P)
    (p : ℕ) [Fact p.Prime] (r : ℕ) where
  chartOrdinary : Ab.{u}
  properOrdinary : Ab.{v}
  chartCompact : Ab.{w}
  hansen : schemeChartLevel T p r ≃+ chartOrdinary
  huber : ellAdicFiniteHOne P p r ≃+ properOrdinary
  restrict : properOrdinary →+ chartOrdinary
  cosp : chartOrdinary →+ schemeChartLevel D p r
  spc : finiteCompactClass j p r →+ chartCompact
  extend : chartCompact →+ properOrdinary
  generic : ∀ y, restrict (huber y) = hansen (schemeChartRestriction gen p r y)
  smooth : Function.Injective cosp
  special : ∀ z, cosp (hansen (finiteChartPullback sp p r z)) = z
  mieda : ∀ z, cosp (restrict (extend (spc z))) =
    schemeChartRestriction ds p r (finiteCompactToNative j p r z)

/-- The ordinary and supported comparison diagram for the signed Ree chart family. -/
abbrev SignedFiniteMiedaDiagram (r : ℕ+) :=
  FiniteAdicRestrictionDiagram.{u,v,w} j₀ d s g ℓ r

private theorem finiteHOne_level_zero (P : Scheme.{0}) (p : ℕ) :
    Subsingleton (ellAdicFiniteHOne P p 0) := by
  unfold ellAdicFiniteHOne
  rw [pow_zero]
  let A := AddCommGrpCat.of (ULift.{1} (ZMod 1))
  have h : IsZero A := AddCommGrpCat.isZero_of_subsingleton _
  let F := constantSheaf (ProEt.topology P) Ab.{1}
  letI : Injective (F.obj A) := (F.map_isZero h).injective
  exact Ext.subsingleton_of_injective _ (F.obj A) 0

theorem signedAlgebraicChartImageOfFiniteMieda [NeZero (ℓ : k₀)]
    (localization : SmoothFiniteBoundaryLocalization ℓ) (coefficient : FiniteBigEtaleComparison P₀ ℓ)
    (diagram : ∀ r : ℕ+, SignedFiniteMiedaDiagram.{u,v,w} hn std ℓ r) :
    SignedAlgebraicChartImage hn std ℓ := by
  intro m x
  cases m with
  | zero =>
    haveI := finiteHOne_level_zero P₀ ℓ
    have hx : x = 0 := Subsingleton.elim _ _
    subst x
    exact ⟨0,by simp only [map_zero]⟩
  | succ m =>
    let r : ℕ+ := ⟨m+1,Nat.succ_pos m⟩
    let a := diagram r
    obtain ⟨y,hy⟩ := finiteImageOfMiedaDiagram j₀ d s g ℓ r a.hansen a.huber
      a.restrict a.cosp a.spc a.extend a.generic a.smooth a.special a.mieda
      (reeResidueFiniteCompactLift n k₀ ℓ localization coefficient r) x
    refine ⟨y,hy.trans ?_⟩
    have factor : (fun i : ChartLabels n => s i ≫ d i) = signedAlgebraicSpecialMap hn std := by
      funext i
      rw [signedAlgebraicSpecialMap_factor,signedAlgebraicSpecialFibre,Category.assoc]
    rw [factor]
    rfl

theorem signedProperOfFiniteMiedaDiagram [NeZero (ℓ : k₀)] [NeZero (ℓ : (reeSignedCompletion hn std).L)]
    (rank : OnePoleArtinSchreierCompactHOne ℓ ℚ_[ℓ]) [∀ m, Finite (ellAdicFiniteHOne P₁ ℓ m)]
    (torsors : FiniteHOneTorsorRepresentation ℓ) (gabber : AffineHenselianFiniteHOne ℓ)
    (localization : SmoothFiniteBoundaryLocalization ℓ) (coefficient : FiniteBigEtaleComparison P₀ ℓ)
    (diagram : ∀ r : ℕ+, SignedFiniteMiedaDiagram.{u,v,w} hn std ℓ r) :
    SignedProperRationalSpecialization hn std ℓ :=
  signedProperOfAlgebraicChartImage hn std ℓ rank torsors gabber
    (signedAlgebraicChartImageOfFiniteMieda hn std ℓ localization coefficient diagram)

end Ree.RationalEquationField
