/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeFourierGrossActualEndpoint
import ReeFourierGrossKummerPoint
import ReeFourierGrossOriginalImage
import ReeFourierGrossPhysical

/-! Compare the Ree Fourier system on the affine parameter line. The
pointed degree-e Kummer map fixes the precise comparison subgroup in the
Gross line. Relative Frobenius is included in the map to the original
affine parameter line. -/

noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Representation Module
open Suzuki.GrossMonodromy
set_option autoImplicit false
set_option maxHeartbeats 300000

variable {n : ℕ} (hn : 1 ≤ n)
variable (x : Spec (.of (reeGenericClosure n)) ⟶ actualGm n)
variable (hx : x ≫ reeMarkedKummerToFree hn = reeFreeGroupPoint n)
variable (deck : reeFreeGeometricFundamentalGroup n →* reeKummerRoots n)
variable (hsub : (reeMarkedKummerFundamentalMap hn x hx).range = deck.ker)
variable (inj : Function.Injective (reeMarkedKummerFundamentalMap hn x hx))

/-- The pointed finite étale map identifies the geometric group of the
degree-e cover with the kernel of its deck quotient. The range and
injectivity are those of the connected cover. -/
def reeMarkedKummerSubgroupEquiv : FiniteEtaleFundamentalGroup x ≃* deck.ker :=
  (MonoidHom.ofInjective inj).trans
    (MulEquiv.subgroupCongr hsub)

def reeOriginalFourierFillMap :
    deck.ker →* FiniteEtaleFundamentalGroup (reeOriginalFourierPoint x) :=
  (reeOriginalFourierFundamentalMap x).comp
    (reeMarkedKummerSubgroupEquiv hn x hx deck hsub inj).symm.toMonoidHom

private theorem reeOriginalFourierFillMap_comp :
    (reeOriginalFourierFillMap hn x hx deck hsub inj).comp
      (reeMarkedKummerSubgroupEquiv hn x hx deck hsub inj).toMonoidHom =
      reeOriginalFourierFundamentalMap x := by
  apply MonoidHom.ext
  intro g
  exact congrArg (reeOriginalFourierFundamentalMap x)
    ((reeMarkedKummerSubgroupEquiv hn x hx deck hsub inj).symm_apply_apply g)

/-- The same lisse pullback comparison on the kernel presentation of
the pointed Kummer fundamental group. -/
def reeOriginalFourier_phaseOverKummer
    {E V W : Type*} [Field E] [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W]
    (r : Representation E (reeFreeGeometricFundamentalGroup n) V)
    (a : Representation E (FiniteEtaleFundamentalGroup (reeOriginalFourierPoint x)) W)
    (phase : Representation.Equiv (r.comp (reeMarkedKummerFundamentalMap hn x hx))
      (a.comp (reeOriginalFourierFundamentalMap x))) :
    Representation.Equiv (r.comp deck.ker.subtype)
      (a.comp (reeOriginalFourierFillMap hn x hx deck hsub inj)) := by
  let e := reeMarkedKummerSubgroupEquiv hn x hx deck hsub inj
  have h (g : FiniteEtaleFundamentalGroup x) :
      (e g : reeFreeGeometricFundamentalGroup n) = reeMarkedKummerFundamentalMap hn x hx g := rfl
  refine Representation.Equiv.mk phase.toLinearEquiv fun g => ?_
  have hg : reeMarkedKummerFundamentalMap hn x hx (e.symm g) = g :=
    (h (e.symm g)).symm.trans (congrArg Subtype.val (e.apply_symm_apply g))
  have intertwines := phase.toIntertwiningMap.isIntertwining' (e.symm g)
  change phase.toLinearMap ∘ₗ r (reeMarkedKummerFundamentalMap hn x hx (e.symm g)) =
    a (reeOriginalFourierFundamentalMap x (e.symm g)) ∘ₗ phase.toLinearMap at intertwines
  rw [hg] at intertwines
  exact intertwines

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharP Ω 3]
variable (ι : reeLaurentClosure n →+* Ω) (ℓ : ℕ) [Fact ℓ.Prime]

abbrev ReeOriginalAffineStalk :=
  (Suzuki.pointSections (primeCoefficientField 3 ℓ) (reeOriginalFourierPoint x)).obj
    (fourierCoefficientCohomologySheaf (K := LaurentTower.Constants n) ℓ n 1)

variable (M : SignedFourierStalkMonodromy hn ι ℓ)
variable {W : Type*} [AddCommGroup W] [Module (primeCoefficientField 3 ℓ) W]
variable [FiniteDimensional (primeCoefficientField 3 ℓ) W]
variable (w : Representation (primeCoefficientField 3 ℓ) (BorelGroup n) W)
variable (criticalRank : finrank (primeCoefficientField 3 ℓ) W = q n * (q n - 1))
local instance : Fintype (ReeField n) := Fintype.ofFinite _
variable (central : ∃ c v, w (borelWild n (ThreeGroup.central c)) v ≠ v)

variable (charts : Representation.Equiv ((M.global hn ι ℓ).comp (reeLaurentInertiaToGlobalFundamentalGroup n))
  (((borelQuadraticLine (E := primeCoefficientField 3 ℓ) n).prod w).comp (reeLaurentInertiaQuotient n)))

variable {Z : Type} [Group Z] (zeroInertia : Z →* deck.ker)
variable (coxeterKilled : ∀ z, reeFreeGeometricMonodromy n (zeroInertia z : deck.ker) = 1)
variable (rigidity : ReeCoverPhysicalRigidity n deck zeroInertia
  (scalarExtension (AlgebraicClosure (primeCoefficientField 3 ℓ)) M.basis (M.global hn ι ℓ)))

/-- The geometric image of the *original additive* Fourier stalk over the
algebraic closure of the constant field. `phase` is the pointed lisse
realization of the `reeMarkedKummer_affineFourierIso`; `onto` is open
restriction followed by topological invariance. -/
def signedFourierGrossOriginalAffineImage
    (a : Representation (primeCoefficientField 3 ℓ)
      (FiniteEtaleFundamentalGroup (reeOriginalFourierPoint x)) (ReeOriginalAffineStalk x ℓ))
    (onto : Function.Surjective (reeOriginalFourierFundamentalMap x))
    (phase : Representation.Equiv ((M.global hn ι ℓ).comp (reeMarkedKummerFundamentalMap hn x hx))
      (a.comp (reeOriginalFourierFundamentalMap x))) :
    a.asGroupHom.range ≃* ReeMatrixGroup n :=
  (reeOriginalFourier_imageEquiv x onto _ a phase).symm.trans
    (signedFourierGrossKummerImage hn ι ℓ M w criticalRank central charts
      deck zeroInertia coxeterKilled rigidity x hx hsub)

end Ree.RationalEquationField
