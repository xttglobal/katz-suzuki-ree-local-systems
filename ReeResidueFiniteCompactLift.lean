/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeChartProperComponents
import SmoothFormalSupportedComparison
import CanonicalNativeBigEtale

/-! A finite-coefficient class on the full proper Gaussian residue curve
lifts to a compactly supported class on the union of its affine charts.
The lift only uses the finite-boundary localization sequence and the
canonical comparison between the two algebraic étale sites. -/

noncomputable section
namespace Katz.AnalyticSite
open CategoryTheory AlgebraicGeometry Ladic

def finiteCompactToNative {U P : Scheme.{0}} (j : U ⟶ P) [Mono j]
    (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ) :
    finiteCompactClass j ℓ r →+ ellAdicFiniteHOne P ℓ r :=
  (bigEtaleToNativeFinite P ℓ r).comp (finiteCompactForget j ℓ r)
end Katz.AnalyticSite

namespace Ree.LaurentTower
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic Ladic.GaussianProper Katz.AnalyticSite
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 300000
variable (n : ℕ) (k : Type) [Field k] [CharP k 3]

theorem reeResidueOpen_finiteBoundary : (Set.range (reeResidueOpen n k))ᶜ.Finite := by
  let P := reeResidueComponents n k
  let U := fun _ : ReeGaussianLabels n => affine (K := k)
  let z := fun i : ReeGaussianLabels n => Sigma.ι P i (infinityPoint (K := k))
  apply (Set.finite_range z).subset
  intro y hy
  obtain ⟨⟨i,s⟩,rfl⟩ := (sigmaMk P).surjective y
  rw [sigmaMk_mk] at hy ⊢
  by_cases inside : s ∈ Set.range (affineInclusion (K := k))
  · obtain ⟨x,rfl⟩ := inside
    exfalso
    apply hy
    refine ⟨(reeResidueAffineUnion n k).hom (Sigma.ι U i x),?_⟩
    exact congrArg (fun f : U i ⟶ reeResidueProper n k => f x) (reeResidueAffineUnion_ι n k i)
  · exact ⟨i,congrArg (Sigma.ι P i) (curve_eq_infinity_of_not_affine s inside).symm⟩

theorem reeResidueFiniteCompactLift [IsAlgClosed k] (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : k)]
    (localization : SmoothFiniteBoundaryLocalization ℓ)
    (coefficient : FiniteBigEtaleComparison (reeResidueProper n k) ℓ) (r : ℕ) :
    Function.Surjective (finiteCompactToNative (reeResidueOpen n k) ℓ r) := by
  letI : IsProper (reeResidueStructure n k) :=
    Katz.FiniteProperCoproduct.finiteCoproduct_proper (reeResidueComponents n k)
      (fun _ => structureMap) (fun _ => inferInstance)
  exact (coefficient r).surjective.comp
    (localization (reeResidueOpen n k) (reeResidueStructure n k) (reeResidueOpen_finiteBoundary n k) r)
end Ree.LaurentTower
