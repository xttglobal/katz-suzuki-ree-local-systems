/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ChartAmbientRestriction
import ReeGaussianSmoothOrdinary
import AnalyticChartCohomologyTower
import GaussChartBanachChartPreimage
import ChartSpecializationCohomology
import GaussChartProperAlgebraicModel

/-! The finite-coefficient square in Mieda, Corollary 2.7 and the proof
of Theorem 2.8, in the smooth case with identity residue map. All four
maps to ordinary cohomology are specified. The supported image is
computed by extension by zero into the given proper compactification.
For application of the published square one must identify specialization
on this test basis and the algebraic and analytic compact coefficients
with the usual ones. -/
noncomputable section
namespace Katz.AnalyticSite
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Ladic Polynomial
open Katz.Affinoid Katz.Affinoid.TatePair Katz.GaussChartSpecialization
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 160000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 15000
set_option maxRecDepth 5000

theorem algebraicOpen_subterminal {U Y : Scheme.{0}} (j : U ⟶ Y) [Mono j] : IsSubterminal (Over.mk j) := by
  intro V a b
  apply Over.OverMorphism.ext
  exact (cancel_mono j).mp ((Over.w a).trans (Over.w b).symm)

local notation "K(" P ")" => Scheme.etaleTopology.over P
local notation "Λ(" l "," r ")" => AddCommGrpCat.of (ULift.{1} (ZMod (l^r)))
local instance compactComparisonGroth {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) :
    IsGrothendieckAbelian.{1} (Sheaf J Ab.{1}) := by
  have : EssentiallySmall.{1} C := inferInstance
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _

abbrev finiteCompactClass {U Y : Scheme.{0}} (j : U ⟶ Y) [Mono j] (ℓ r : ℕ) :=
  Sheaf.H.{1,1} (((supportedConstants (Over.mk j) (algebraicOpen_subterminal j) K(Y)).obj Λ(ℓ,r))) 1

def finiteCompactForget {U Y : Scheme.{0}} (j : U ⟶ Y) [Mono j] (ℓ r : ℕ) :
    finiteCompactClass j ℓ r →+ Sheaf.H.{1,1} ((constantSheaf K(Y) Ab.{1}).obj Λ(ℓ,r)) 1 :=
  Sheaf.H.map ((supportToConstant K(Y) (Over.mk j) (algebraicOpen_subterminal j)).app Λ(ℓ,r)) 1

/-- Surjectivity in the open/closed localization sequence for a finite
closed complement over an algebraically closed field: H¹ of its
reduction is the product of H¹ of geometric points, hence zero. -/
def SmoothFiniteBoundaryLocalization (ℓ : ℕ) : Prop :=
  ∀ {k : Type} [Field k] [IsAlgClosed k] [NeZero (ℓ : k)] {U Y : Scheme.{0}}
    (j : U ⟶ Y) [IsOpenImmersion j] (p : Y ⟶ Spec (.of k)) [IsProper p] [Smooth p],
    (Set.range j)ᶜ.Finite → ∀ r, Function.Surjective (finiteCompactForget j ℓ r)

attribute [local irreducible] strictTopology TatePair.etaleTopology

def SmoothFormalSupportedComparison (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ {L k A D : Type} [Field L] [Field k] [IsAlgClosed L] [IsAlgClosed k]
    [NeZero (ℓ : k)] [CommRing A] [Algebra L[X] A] [CommRing D] [Algebra k[X] D]
    [Module.Free k[X] D] [Module.Finite k[X] D] {v : Valuation L NNReal}
    [CompleteSpace (WithAbs (valuationRealAbsoluteValue v))]
    {c : k →+* L} {unit : ∀ x : k, x ≠ 0 → v (c x) = 1} {a : L} {t : Lˣ}
    (red : GaussSectionReduction v c unit) (model : ChartModelEquiv v c a t A D)
    (π : L) (nz : π ≠ 0) (small : v π < 1),
    Smooth (Spec.map (CommRingCat.ofHom ((algebraMap k[X] D).comp C))) →
    ∀ {Y P : Scheme.{0}} (js : Spec (.of D) ⟶ Y) [IsOpenImmersion js]
      (ps : Y ⟶ Spec (.of k)) [IsProper ps]
      (_ : js ≫ ps = Spec.map (CommRingCat.ofHom ((algebraMap k[X] D).comp C)))
      (j : Spec (.of A) ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of L)) [IsProper p]
      (sq : j ≫ p = Spec.map (CommRingCat.ofHom ((algebraMap L[X] A).comp C)))
      (geo : StrictEtaleGeometry v),
    let V := completedChartPair red model π nz small
    let U := op (chartTest v p red model π nz small j sq)
    let G := ordinarySpecializationBasis red model π nz small
    let J := etaleTopology V
    let JP := strictTopology v p
    ∀ [h : G.IsCocontinuous J K(Spec (.of D))] (r : ℕ) (x : finiteCompactClass js ℓ r),
      ∃ y : Sheaf.H.{1,1} (((supportedConstants U (chartTest_subterminal v p red model π nz small j sq) JP).obj Λ(ℓ,r))) 1,
        ambientTestRestriction v p U geo Λ(ℓ,r) 1
          (Sheaf.H.map ((supportToConstant JP U (chartTest_subterminal v p red model π nz small j sq)).app Λ(ℓ,r)) 1 y) =
        geometricCohomology G J K(Spec (.of D)) Λ(ℓ,r) 1
          (geometricCohomology (Over.map js) K(Spec (.of D)) K(Y) Λ(ℓ,r) 1 (finiteCompactForget js ℓ r x))

end Katz.AnalyticSite
