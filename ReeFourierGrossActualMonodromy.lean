/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeFourierGrossCompletedPoint
import ReeFourierGrossPointed

/-! Continuous lisse realization of the Fourier sheaf at the signed
completed point, and its global geometric representation. -/

noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Ree.FourierGrossStalk
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {n : ℕ} (hn : 1 ≤ n) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharP Ω 3]
variable (ι : reeLaurentClosure n →+* Ω) (ℓ : ℕ) [Fact ℓ.Prime]

abbrev signedFourierSheaf :=
  descendedFourierCoefficientCohomologySheaf (LaurentTower.Constants n) ℓ n 1

abbrev SignedFourierStalk :=
  (Suzuki.pointSections (primeCoefficientField 3 ℓ) (signedChartCompleteFourierPoint hn ι)).obj
    (signedFourierSheaf (n := n) ℓ)

private abbrev π := FiniteEtaleFundamentalGroup (signedChartCompleteFourierPoint hn ι)
local notation "T" => primeCoefficientField 3 ℓ

/-- A realization of the Fourier coefficient sheaf on its completed
geometric stalk. Its pointwise formula is exactly precomposition. -/
structure SignedFourierStalkMonodromy where
  action : Representation T (π hn ι) (SignedFourierStalk hn ι ℓ)
  basis : Module.Basis (Fin (D n)) T (SignedFourierStalk hn ι ℓ)
  continuousEntries :
    letI : TopologicalSpace (π hn ι) := fiberFunctorAutomorphismTopology
      (finiteEtaleGeometricFiber (signedChartCompleteFourierPoint hn ι))
    ∀ i j, Continuous (fun g : π hn ι => basis.repr (action g (basis j)) i)
  pointAction : ∀ (σ : Spec (.of Ω) ≅ Spec (.of Ω))
      (hσ : σ.hom ≫ signedChartCompleteFourierPoint hn ι = signedChartCompleteFourierPoint hn ι),
    action (finiteEtaleFiberPrecompose (signedChartCompleteFourierPoint hn ι) σ hσ) =
      ((Suzuki.pointSectionsAction T (signedChartCompleteFourierPoint hn ι) σ.hom hσ).app
        (signedFourierSheaf (n := n) ℓ)).hom

/-- The lissity theorem of Katz, followed by the standard pointed
realization, yields the required action and its rank-normalized basis. -/
theorem signedFourierStalkMonodromy_nonempty [NeZero (ℓ : Ω)]
    (realize : PointedLadicRealization ℓ T)
    (lisse : IsLisseOfRank (signedFourierSheaf (n := n) ℓ) (D n)) :
    Nonempty (SignedFourierStalkMonodromy hn ι ℓ) := by
  letI := signedChartCompleteConstants ι
  obtain ⟨ρ, b, hcont, hρ⟩ := descendedStalk_pointed n ℓ (D n) (signedChartCompleteUnit hn ι) realize lisse
  exact ⟨⟨ρ, b, hcont, fun σ hσ => LinearMap.ext (hρ σ hσ)⟩⟩

def SignedFourierStalkMonodromy.global (M : SignedFourierStalkMonodromy hn ι ℓ) :
    Representation T (reeFreeGeometricFundamentalGroup n) (SignedFourierStalk hn ι ℓ) :=
  reeSignedFourierRepresentation hn ι M.action

/-- One grouped expression for the semilinear action on the completed
stalk. Using it on both sides retains the same point transport. -/
def signedCompletePointSectionAction
    (g : ReeLaurentAbsoluteGaloisGroup n) (σ : Ω ≃+* Ω)
    (he : ∀ x, σ (ι x) = ι (g x)) :
    Module.End T (SignedFourierStalk hn ι ℓ) :=
  ((Suzuki.pointSectionsAction T (signedChartCompleteFourierPoint hn ι)
    (Scheme.Spec.mapIso σ.toCommRingCatIso.op).hom
    (signedChartCompleteFourierPoint_fixed hn ι g σ he)).app
    (signedFourierSheaf (n := n) ℓ)).hom

theorem SignedFourierStalkMonodromy.global_inertia (M : SignedFourierStalkMonodromy hn ι ℓ)
    (g : ReeLaurentAbsoluteGaloisGroup n) (σ : Ω ≃+* Ω)
    (he : ∀ x, σ (ι x) = ι (g x)) :
    (M.global hn ι ℓ).comp (reeLaurentInertiaToGlobalFundamentalGroup n) g =
      signedCompletePointSectionAction hn ι ℓ g σ he :=
  (reeSignedFourierRepresentation_inertia hn ι M.action g σ he).trans
    (M.pointAction _ _)

end Ree.RationalEquationField
