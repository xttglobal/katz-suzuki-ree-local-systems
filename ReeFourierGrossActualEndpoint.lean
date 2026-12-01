/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeFourierGrossActualMonodromy
import ReeFourierGrossKummer

/-! Apply the verified Ree representation comparison to the descended
Fourier sheaf, with its global action calculated at the signed completed
point. The underlying chart equivalence may be obtained pointwise from the
semilinear action; there is no alternative inertia map in the statement. -/

noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Representation Module
open Suzuki.GrossMonodromy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000

variable {n : ℕ} (hn : 1 ≤ n) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharP Ω 3]
variable (ι : reeLaurentClosure n →+* Ω) (ℓ : ℕ) [Fact ℓ.Prime]
local instance : Fintype (ReeField n) := Fintype.ofFinite _

variable {W : Type*} [AddCommGroup W] [Module (primeCoefficientField 3 ℓ) W]

private def chartEquivOfAction {E G V W : Type*} [Field E] [Group G]
    [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W]
    (r : Representation E G V) (s : Representation E G W)
    (a : G → Module.End E V) (same : ∀ g, r g = a g)
    (e : V ≃ₗ[E] W)
    (equivariance : ∀ g, e.toLinearMap ∘ₗ a g = s g ∘ₗ e.toLinearMap) :
    Representation.Equiv r s :=
  Representation.Equiv.mk e fun g =>
    (congrArg (e.toLinearMap ∘ₗ ·) (same g)).trans (equivariance g)

def signedFourierInertiaChartEquiv (M : SignedFourierStalkMonodromy hn ι ℓ)
    (w : Representation (primeCoefficientField 3 ℓ) (BorelGroup n) W)
    (g₀ : ReeLaurentAbsoluteGaloisGroup n → Ω ≃+* Ω)
    (hg₀ : ∀ g x, g₀ g (ι x) = ι (g x))
    (e : SignedFourierStalk hn ι ℓ ≃ₗ[(primeCoefficientField 3 ℓ)] (primeCoefficientField 3 ℓ) × W)
    (equivariance : ∀ g,
      e.toLinearMap ∘ₗ signedCompletePointSectionAction hn ι ℓ g (g₀ g) (hg₀ g) =
        ((borelQuadraticLine (E := primeCoefficientField 3 ℓ) n).prod w)
          (reeLaurentInertiaQuotient n g) ∘ₗ e.toLinearMap) :
    Representation.Equiv ((M.global hn ι ℓ).comp (reeLaurentInertiaToGlobalFundamentalGroup n))
      (((borelQuadraticLine (E := primeCoefficientField 3 ℓ) n).prod w).comp (reeLaurentInertiaQuotient n)) :=
  chartEquivOfAction _ _
    (fun g => signedCompletePointSectionAction hn ι ℓ g (g₀ g) (hg₀ g))
    (fun g => M.global_inertia hn ι ℓ g (g₀ g) (hg₀ g)) e equivariance

variable (M : SignedFourierStalkMonodromy hn ι ℓ)
variable [FiniteDimensional (primeCoefficientField 3 ℓ) W] (w : Representation (primeCoefficientField 3 ℓ) (BorelGroup n) W)
variable (criticalRank : finrank (primeCoefficientField 3 ℓ) W = q n * (q n - 1))
variable (central : ∃ c x, w (borelWild n (ThreeGroup.central c)) x ≠ x)
variable (charts : Representation.Equiv ((M.global hn ι ℓ).comp (reeLaurentInertiaToGlobalFundamentalGroup n))
  (((borelQuadraticLine (E := (primeCoefficientField 3 ℓ)) n).prod w).comp (reeLaurentInertiaQuotient n)))

/-- The Fourier stalk matches the equation-curve representation at the marked
Laurent point, with the characteristic-zero trace argument performed after
extending its finite `ℓ`-adic coefficient field. -/
def signedFourierGrossLocal :
    Representation.Equiv
      ((scalarExtension (AlgebraicClosure (primeCoefficientField 3 ℓ)) M.basis (M.global hn ι ℓ)).comp (reeLaurentInertiaToGlobalFundamentalGroup n))
      ((reeActualGlobalDegreeDLinearRepresentation (E := AlgebraicClosure (primeCoefficientField 3 ℓ)) n).comp (reeLaurentInertiaToGlobalFundamentalGroup n)) :=
  reeNativeChartInertiaMatch n hn (M.global hn ι ℓ) w M.basis criticalRank central charts

variable (deck : (reeFreeGeometricFundamentalGroup n) →* reeKummerRoots n)
variable {Z : Type} [Group Z] (zeroInertia : Z →* deck.ker)
variable (coxeterKilled : ∀ z, reeFreeGeometricMonodromy n (zeroInertia z : deck.ker) = 1)
variable (rigidity : ReeCoverPhysicalRigidity n deck zeroInertia
  (scalarExtension (AlgebraicClosure (primeCoefficientField 3 ℓ)) M.basis (M.global hn ι ℓ)))

/-- Monodromy of the original finite-coefficient Fourier stalk on the
pointed degree-e Kummer cover. SGA 1 supplies the range equation for its
connected finite étale torsor. -/
def signedFourierGrossKummerImage
    (x : Spec (.of (reeGenericClosure n)) ⟶ actualGm n)
    (hx : x ≫ reeMarkedKummerToFree hn = reeFreeGroupPoint n)
    (hsub : (reeMarkedKummerFundamentalMap hn x hx).range = deck.ker) :
    (Representation.asGroupHom
      ((M.global hn ι ℓ).comp (reeMarkedKummerFundamentalMap hn x hx))).range ≃* ReeMatrixGroup n :=
  (reeMarkedKummer_imageEquiv hn x hx deck hsub (M.global hn ι ℓ)).trans
    (reeNativeFourierGrossImage n hn deck zeroInertia coxeterKilled
      (M.global hn ι ℓ) w M.basis criticalRank central charts rigidity)

/-- The comparison descends to the marked multiplicative line. The
remaining surjectivity of the cyclic quotient at infinity is the tame
Kummer property of the specific étale cover. -/
def signedFourierGrossDownstairs
    (inertiaSurjective : Function.Surjective (deck.comp (reeLaurentInertiaToGlobalFundamentalGroup n))) :
    Representation.Equiv (scalarExtension (AlgebraicClosure (primeCoefficientField 3 ℓ)) M.basis (M.global hn ι ℓ))
      (reeActualGlobalDegreeDLinearRepresentation (E := AlgebraicClosure (primeCoefficientField 3 ℓ)) n) :=
  let ρ := scalarExtension (AlgebraicClosure (primeCoefficientField 3 ℓ)) M.basis (M.global hn ι ℓ)
  let localMatch := signedFourierGrossLocal hn ι ℓ M w criticalRank central charts
  let upstairs := reeFourierGrossUpstairs n deck zeroInertia coxeterKilled ρ rigidity localMatch
  reeFourierGrossDownstairs n deck (reeKummerRoots_order n) inertiaSurjective ρ localMatch upstairs

end Ree.RationalEquationField
