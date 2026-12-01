/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeKatzPointedRealization
import ReeFourierGrossGlobalClosure
import ReeKatzLocalMonodromy
import ReeKatzGeometricImage

/-! Original affine Ree monodromy using one simultaneous pointed lisse
realization. The chart theorem supplies precisely the signed local
quadratic and critical decomposition. -/

noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Katz Representation Module
open Suzuki.GrossMonodromy
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) [Fact ℓ.Prime]
variable [NeZero (ℓ : LaurentTower.Constants n)]
variable (std : PointedLisseFunctoriality ℓ (primeCoefficientField 3 ℓ))
variable (lisse : IsLisseOfRank (reeKatzAffineSheaf (n := n) ℓ) (D n))

abbrev reeOriginalKummerPoint :=
  (reeMarkedKummer_point_exists hn).choose

private theorem reeOriginalKummerPoint_fac :
    reeOriginalKummerPoint hn ≫ reeMarkedKummerToFree hn = reeFreeGroupPoint n :=
  (reeMarkedKummer_point_exists hn).choose_spec

abbrev reeKatzRealizedAffine :=
  (realizedOriginalAffine ℓ std lisse (reeOriginalKummerPoint hn)).action

/-- Katz's affine physical rigidity, on the same canonical realization
used for the Kummer restriction. Only the finite Gross competitor and
the inertia at infinity occur here. -/
abbrev reeKatzAffineOnePunctureRigidity : Prop :=
  let x := reeOriginalKummerPoint hn
  let hx := reeOriginalKummerPoint_fac hn
  let a := realizedOriginalAffine ℓ std lisse x
  ∀ (deck : reeFreeGeometricFundamentalGroup n →* reeKummerRoots n)
    (inj : Function.Injective (reeMarkedKummerFundamentalMap hn x hx))
    (hsub : (reeMarkedKummerFundamentalMap hn x hx).range = deck.ker),
      OriginalAffineRigidOnReeCover hn x hx deck inj hsub
        (scalarExtension (AlgebraicClosure (primeCoefficientField 3 ℓ)) a.basis a.action)

variable (valued : LaurentCompletionTheory) (cohom : ReeLocalComparisonAt hn valued ℓ)
variable (tame : FiniteTamePowerFilling) (subgroup : PointedPowerCoverSubgroup)
variable (frob : AffinePowerFundamentalInvariance) (openSurj : AffineOpenFundamentalSurjectivity)
variable (rigid : reeKatzAffineOnePunctureRigidity hn ℓ std lisse)

include valued cohom tame subgroup frob openSurj rigid in
/-- The representation on Katz's original affine Fourier sheaf has the
full Ree geometric image. All global operations use the affine and
multiplicative parameter schemes. -/
def reeKatzOriginalAffineImage :
    (reeKatzRealizedAffine hn ℓ std lisse).asGroupHom.range ≃* ReeMatrixGroup n := by
  let x := reeOriginalKummerPoint hn
  let hx := reeOriginalKummerPoint_fac hn
  let C := reeSignedCompletion hn valued
  let ι := C.embed
  let constants := signedCompletedConstants hn valued
  letI : NeZero (ℓ : C.L) := ⟨by
    rw [← map_natCast constants]
    exact (map_ne_zero constants).mpr (NeZero.ne (ℓ : LaurentTower.Constants n))⟩
  let m := realizedSignedFourier hn ℓ std lisse ι
  letI := (LaurentTower.gaussianOpen_compactRank (k := LaurentTower.Constants n) ℓ
    (primeCoefficientField 3 ℓ) cohom.rank).2.1
  let localData := reeKatzLocalMonodromy hn valued ℓ m cohom
  let w := localData.choose
  let a := realizedOriginalAffine ℓ std lisse x
  let phase := (realizedFourierComparison hn ℓ std lisse ι x hx).some
  exact signedFourierGrossOriginalAffineImage_of_powerFilling hn ι ℓ m w localData.choose_spec.1
    localData.choose_spec.2.1 localData.choose_spec.2.2.some x hx a.action a.basis
    tame subgroup frob openSurj phase rigid

include valued cohom tame subgroup frob openSurj rigid in
/-- The geometric matrix group of Katz's original affine Ree system over the
algebraic closure of its coefficient field, for every q = 3^(2n+1), n ≥ 1. -/
theorem katzOriginalReeGeometricMonodromy :
    let T := primeCoefficientField 3 ℓ
    let a := realizedOriginalAffine ℓ std lisse (reeOriginalKummerPoint hn)
    let H := (scalarExtension (AlgebraicClosure T) a.basis a.action).toHomUnits.range
    let points := reeStalkMatrixPoint (E := AlgebraicClosure T) (D n) '' H.carrier
    closure points = points ∧ Nonempty (H ≃* ReeMatrixGroup n) :=
  let a := realizedOriginalAffine ℓ std lisse (reeOriginalKummerPoint hn)
  reeOriginalGeometricMatrixImage (reeOriginalKummerPoint hn) ℓ a.action a.basis
    (reeKatzOriginalAffineImage hn ℓ std lisse valued cohom tame subgroup frob openSurj rigid)

end Ree.RationalEquationField
