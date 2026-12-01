/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AnalyticCompactSupportMap
import GaussChartBanachOpenComparison
import Ladic.PadicConstantSystem

/-! The natural extension-by-zero morphism from a chart to a proper
ambient curve with no support condition at the target. The coefficient
tower and its map on cohomology use the finite reduction maps. -/
noncomputable section
namespace Katz.AnalyticSite
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Ladic Katz.GaussChartSpecialization Polynomial
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) (V : C) (hv : IsSubterminal V)

/-- The adjoint of the constant section on the subterminal open. -/
def supportToConstant : supportedConstants V hv J ⟶ constantSheaf J Ab.{1} where
  app Λ := ((supportedConstantsAdj V hv J).homEquiv _ _).symm
    ((toSheafify J ((Functor.const Cᵒᵖ).obj Λ)).app (op V))
  naturality {Λ Γ} f := by
    apply (supportedConstantsAdj V hv J).homEquiv_naturality_right_square
    exact NatTrans.congr_app (toSheafify_naturality J ((Functor.const Cᵒᵖ).map f)) (op V)

variable {L : Type} [Field L] (v : Valuation L NNReal) {P : Scheme.{0}} (p : P ⟶ Spec (.of L))
local notation "S" => (StrictTests v p)ᵒᵖ
local notation "Jₚ" => strictTopology v p
local instance : IsGrothendieckAbelian.{1} (Sheaf Jₚ Ab.{1}) := by
  have : EssentiallySmall.{1} S := inferInstance
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _

variable {k A D : Type} [Field k] [CommRing A] [Algebra L[X] A] [CommRing D] [Algebra k[X] D]
    [Module.Free k[X] D] [Module.Finite k[X] D] {c : k →+* L} {unit : ∀ s : k, s ≠ 0 → v (c s) = 1}
    {a : L} {r : Lˣ} (red : GaussSectionReduction v c unit) (model : ChartModelEquiv v c a r A D)
    (π : L) (nz : π ≠ 0) (small : v π < 1)
    (j : Spec (.of A) ⟶ P) [IsOpenImmersion j] (square : j ≫ p = Spec.map (CommRingCat.ofHom ((algebraMap L[X] A).comp (Polynomial.C : L →+* L[X]))))
local notation "U" => op (chartTest v p red model π nz small j square)
local notation "hu" => chartTest_subterminal v p red model π nz small j square
local notation "T" => supportedConstants.{1,0} U hu Jₚ
def finiteAdditiveSystem (ℓ : ℕ) := padicFiniteRingSystem.{0} ℓ ⋙ forget₂ RingCat Ab.{1}

def chartExtensionTower (ℓ i : ℕ) :
    (finiteAdditiveSystem ℓ ⋙ T) ⋙ Sheaf.functorH.{1,1,0,1} Jₚ i ⟶
      (finiteAdditiveSystem ℓ ⋙ constantSheaf Jₚ Ab.{1}) ⋙ Sheaf.functorH.{1,1,0,1} Jₚ i :=
  Functor.whiskerRight (Functor.whiskerLeft (finiteAdditiveSystem ℓ) (supportToConstant Jₚ U hu)) _

/-- The integral map between the compatible finite-level cohomology
classes, taken in abelian groups. -/
def chartExtensionLimit (ℓ i : ℕ) :=
  lim.map (chartExtensionTower v p red model π nz small j square ℓ i)

end Katz.AnalyticSite
