/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeFourierGrossOriginalRigidity

/-! The original additive Fourier image, using the signed local
quadratic and critical chart representation. The finite Gross extension,
pointed Kummer subgroup, and affine Frobenius map are constructed on the
original schemes. -/

noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Katz Representation Module
open Suzuki.GrossMonodromy
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 150000

section GenericComparison

variable {n : ℕ} {T : Type} [Field T] [CharZero T]
variable {V A W : Type*} [AddCommGroup V] [Module T V]
variable [AddCommGroup A] [Module T A] [AddCommGroup W] [Module T W] [FiniteDimensional T W]
local instance : Fintype (ReeField n) := Fintype.ofFinite _

private def originalAffineImageOfRigidity
    (hn : 1 ≤ n)
    (r : Representation T (reeFreeGeometricFundamentalGroup n) V)
    (w : Representation T (BorelGroup n) W)
    (criticalRank : finrank T W = q n * (q n - 1))
    (central : ∃ c v, w (borelWild n (ThreeGroup.central c)) v ≠ v)
    (charts : Representation.Equiv (r.comp (reeLaurentInertiaToGlobalFundamentalGroup n))
      (((borelQuadraticLine (E := T) n).prod w).comp (reeLaurentInertiaQuotient n)))
    (x : Spec (.of (reeGenericClosure n)) ⟶ actualGm n)
    (hx : x ≫ reeMarkedKummerToFree hn = reeFreeGroupPoint n)
    (a : Representation T (FiniteEtaleFundamentalGroup (reeOriginalFourierPoint x)) A)
    (rbasis : Basis (Fin (D n)) T V) (abasis : Basis (Fin (D n)) T A)
    (tame : FiniteTamePowerFilling) (subgroup : PointedPowerCoverSubgroup)
    (frob : AffinePowerFundamentalInvariance) (openSurj : AffineOpenFundamentalSurjectivity)
    (phase : Representation.Equiv (r.comp (reeMarkedKummerFundamentalMap hn x hx))
      (a.comp (reeOriginalFourierFundamentalMap x)))
    (rigid : ∀ (deck : reeFreeGeometricFundamentalGroup n →* reeKummerRoots n)
      (inj : Function.Injective (reeMarkedKummerFundamentalMap hn x hx))
      (hsub : (reeMarkedKummerFundamentalMap hn x hx).range = deck.ker),
        OriginalAffineRigidOnReeCover hn x hx deck inj hsub
          (scalarExtension (AlgebraicClosure T) abasis a)) :
    a.asGroupHom.range ≃* ReeMatrixGroup n := by
  letI : FiniteDimensional T V := Module.Finite.of_basis rbasis
  let E := AlgebraicClosure T
  let rL := scalarExtension E rbasis r
  let aL := scalarExtension E abasis a
  let p := reeMarkedKummerFundamentalMap hn x hx
  let j := reeOriginalFourierFundamentalMap x
  let K := reeMarkedKummer_subgroup hn x hx subgroup
  let d := K.choose
  let inj := K.choose_spec.1
  let hsub := K.choose_spec.2
  have ePhase : Representation.Equiv (rL.comp p) (aL.comp j) :=
    reeScalarExtensionEquiv (F := E) (r.comp p) (a.comp j) rbasis abasis phase
  let phaseK := reeOriginalFourier_phaseOverKummer hn x hx d hsub inj rL aL ePhase
  let localIso := reeNativeChartInertiaMatch n hn r w rbasis criticalRank central charts
  let up := reeOriginalAffineCompare hn x hx d inj hsub rL aL tame frob phaseK localIso (rigid d inj hsub)
  let im := reeFourierGrossImage n hn d rL up
  let im₀ := (scalarExtension_imageEquiv E rbasis (r.comp d.ker.subtype)).trans im
  let imK := (reeMarkedKummer_imageEquiv hn x hx d hsub r).trans im₀
  exact (reeOriginalFourier_imageEquiv x (reeOriginalFourierFundamentalMap_onto x frob openSurj)
    (r.comp p) a phase).symm.trans imK

end GenericComparison

variable {n : ℕ} (hn : 1 ≤ n)
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharP Ω 3]
variable (ι : reeLaurentClosure n →+* Ω) (ℓ : ℕ) [Fact ℓ.Prime]
variable (M : SignedFourierStalkMonodromy hn ι ℓ)
variable {W : Type*} [AddCommGroup W] [Module (primeCoefficientField 3 ℓ) W]
variable [FiniteDimensional (primeCoefficientField 3 ℓ) W]
variable (w : Representation (primeCoefficientField 3 ℓ) (BorelGroup n) W)
local instance : Fintype (ReeField n) := Fintype.ofFinite _
variable (criticalRank : finrank (primeCoefficientField 3 ℓ) W = q n * (q n - 1))
variable (central : ∃ c v, w (borelWild n (ThreeGroup.central c)) v ≠ v)
variable (charts : Representation.Equiv ((M.global hn ι ℓ).comp (reeLaurentInertiaToGlobalFundamentalGroup n))
  (((borelQuadraticLine (E := primeCoefficientField 3 ℓ) n).prod w).comp (reeLaurentInertiaQuotient n)))

variable (x : Spec (.of (reeGenericClosure n)) ⟶ actualGm n)
variable (hx : x ≫ reeMarkedKummerToFree hn = reeFreeGroupPoint n)

variable (a : Representation (primeCoefficientField 3 ℓ)
  (FiniteEtaleFundamentalGroup (reeOriginalFourierPoint x)) (ReeOriginalAffineStalk x ℓ))
variable (basis : Basis (Fin (D n)) (primeCoefficientField 3 ℓ) (ReeOriginalAffineStalk x ℓ))

/-- Here the standard pointed lisse realization applies to
`reeMarkedKummer_affineFourierIso`. The last hypothesis is Katz's affine
physical rigidity for the finite competitor, at the restriction of the
marked point at infinity. -/
def signedFourierGrossOriginalAffineImage_of_powerFilling
    (tame : FiniteTamePowerFilling) (subgroup : PointedPowerCoverSubgroup)
    (frob : AffinePowerFundamentalInvariance) (openSurj : AffineOpenFundamentalSurjectivity)
    (phase : Representation.Equiv ((M.global hn ι ℓ).comp (reeMarkedKummerFundamentalMap hn x hx))
      (a.comp (reeOriginalFourierFundamentalMap x)))
    (rigid : ∀ (deck : reeFreeGeometricFundamentalGroup n →* reeKummerRoots n)
      (inj : Function.Injective (reeMarkedKummerFundamentalMap hn x hx))
      (hsub : (reeMarkedKummerFundamentalMap hn x hx).range = deck.ker),
        OriginalAffineRigidOnReeCover hn x hx deck inj hsub
          (scalarExtension (AlgebraicClosure (primeCoefficientField 3 ℓ)) basis a)) :
    a.asGroupHom.range ≃* ReeMatrixGroup n :=
  originalAffineImageOfRigidity hn (M.global hn ι ℓ) w criticalRank central charts x hx
    a M.basis basis tame subgroup frob openSurj phase rigid

end Ree.RationalEquationField
