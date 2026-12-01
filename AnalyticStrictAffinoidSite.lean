/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AnalyticAffinoidTestSite
import GaussChartStrictTatePresentation
import GaussChartBanachPairObject
import Ladic.OpenExtension
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

/-! Strict affinoid tests and the extension-by-zero functor from a
completed chart into an algebraic compactification at torsion levels.
Subterminality follows from uniqueness of continuous extension on the
chart and cancellation of the original open immersion. -/
noncomputable section
namespace Katz.AnalyticSite
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Ladic Katz.Affinoid Katz.GaussChartSpecialization Katz.FormalSpecialization Polynomial
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1100000
variable {L : Type} [Field L] (v : Valuation L NNReal)

/-- A strict affinoid is presented over its specified base field. The
finite-variable restricted polynomial ring localized at π carries its
Tate topology, and coefficients of the ground valuation ring are fixed. -/
def Strict (M : TatePair.{0}) (u : L →+* M.ring) : Prop :=
  ∃ (π : L) (_ : π ≠ 0) (small : v π < 1) (n : ℕ),
    let p := (⟨π,small.le⟩ : v.valuationSubring)
    letI := tateTopology (restrictedParameter p n) (strictTateAlgebra p n)
    ∃ g : strictTateAlgebra p n →+* M.ring, Function.Surjective g ∧ Continuous g ∧ IsOpenMap g ∧
      ∀ b : v.valuationSubring, g (algebraMap (restrictedPolynomials _ p n) _
        (algebraMap (MvPolynomial (Fin n) _) _ (MvPolynomial.C b))) = u b.val

variable {P : Scheme.{0}} (p : P ⟶ Spec (.of L))
abbrev StrictTests := ObjectProperty.FullSubcategory (fun M : AffinoidTests v p => Strict v M.1 M.2.ground)

def strictPrecoverage : Precoverage (StrictTests v p)ᵒᵖ where
  coverings M R := ∀ z : M.unop.obj.1.points, ∃ (N : (StrictTests v p)ᵒᵖ) (g : N ⟶ M),
    R g ∧ TatePair.StandardMap g.unop.hom.val ∧ z ∈ Set.range (TatePair.Hom.points g.unop.hom.val)

def strictTopology : GrothendieckTopology (StrictTests v p)ᵒᵖ := (strictPrecoverage v p).toGrothendieck

variable {k A D : Type} [Field k] [CommRing A] [Algebra L[X] A] [CommRing D] [Algebra k[X] D]
    [Module.Free k[X] D] [Module.Finite k[X] D] {c : k →+* L} {unit : ∀ s : k, s ≠ 0 → v (c s) = 1}
    {a : L} {r : Lˣ} (red : GaussSectionReduction v c unit) (model : ChartModelEquiv v c a r A D)
    (π : L) (nz : π ≠ 0) (small : v π < 1)
local notation "ch" => canonicalChartModel v c a r A D unit red model
local notation "base" => (algebraMap L[X] A).comp (C : L →+* L[X])
local notation "V" => completedChartPair red model π nz small

theorem chartPair_strict : Strict v V ((ch).restrict.comp base) := by
  letI := (integralGaussConstants v c unit).toAlgebra
  obtain ⟨n,g,surj,cont,opn,coeff⟩ := chart_strictTatePresentation red model π nz small
  refine ⟨π,nz,small,n,g,surj,cont,opn,fun b => ?_⟩
  exact (coeff b).trans ((chart_generic_groundScalar red model b).trans (chart_restrict_constant red model b.val).symm)

variable (j : Spec (.of A) ⟶ P) [IsOpenImmersion j] (square : j ≫ p = Spec.map (CommRingCat.ofHom ((algebraMap L[X] A).comp (C : L →+* L[X]))))

def chartTest : StrictTests v p :=
  ⟨affineTest v p base j square V (ch).restrict (chartPair_ground_continuous red model π nz small)
      (chartPair_ground_integral red model π nz small), chartPair_strict v red model π nz small⟩

local notation "U" => Opposite.op (chartTest v p red model π nz small j square)
theorem chartTest_subterminal : IsSubterminal U := by
  intro N f g
  apply Quiver.Hom.unop_inj
  apply ObjectProperty.hom_ext
  apply Subtype.ext
  apply TatePair.Hom.ext
  apply chart_lifts_unique red model π nz small f.unop.hom.val.cont g.unop.hom.val.cont
  apply factorMap_unique j
  have eq := congrArg Test.point (f.unop.hom.property.trans g.unop.hom.property.symm)
  change Spec.map _ ≫ Spec.map _ ≫ j = Spec.map _ ≫ Spec.map _ ≫ j at eq
  rw [← Category.assoc,← Category.assoc,← Spec.map_comp,← Spec.map_comp] at eq
  exact eq

/-- On these sites j! and restriction are the sheaf functors for the
subterminal chart in the compactification. -/
def chartExtension := openExtensionSheafFunctor.{1,0,1} U (chartTest_subterminal v p red model π nz small j square) (strictTopology v p)

def chartExtension_adjunction :
    chartExtension v p red model π nz small j square ⊣ (strictTopology v p).overPullback Ab.{1} U :=
  openExtensionSheafAdjunction U (chartTest_subterminal v p red model π nz small j square) _

def chartSupportedCoefficient (Λ : Type) [AddCommGroup Λ] : Sheaf (strictTopology v p) Ab.{1} :=
  (chartExtension v p red model π nz small j square).obj ((constantSheaf ((strictTopology v p).over U) Ab.{1}).obj (AddCommGrpCat.of (ULift.{1} Λ)))

end Katz.AnalyticSite
