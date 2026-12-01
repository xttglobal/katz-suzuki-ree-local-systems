/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePointedLisseFunctoriality
import ReeFourierGrossAffineApplication

/-! Choose both Fourier representations through a single pointed lisse
realization. The exact lisse descent is checked on the
prime-to-characteristic power cover. -/

noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Katz Polynomial
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false

private abbrev k (n : ℕ) := LaurentTower.Constants n
private abbrev T (ℓ : ℕ) [Fact ℓ.Prime] := primeCoefficientField 3 ℓ

local instance laurent_isNoetherian (k₁ : Type) [Field k₁] :
    IsNoetherianRing (LaurentPolynomial k₁) :=
  IsLocalization.isNoetherianRing (Submonoid.powers (X : k₁[X])) (LaurentPolynomial k₁) inferInstance

local instance laurent_isIntegrallyClosed (k₁ : Type) [Field k₁] :
    IsIntegrallyClosed (LaurentPolynomial k₁) :=
  isIntegrallyClosed_of_isLocalization (LaurentPolynomial k₁) (Submonoid.powers (X : k₁[X]))
    (by rintro f ⟨m, rfl⟩; exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ X_ne_zero))

variable {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : k n)]
variable (std : PointedLisseFunctoriality ℓ (T ℓ))

abbrev reeKatzAffineSheaf := fourierCoefficientCohomologySheaf (K := k n) ℓ n 1

private theorem ellLaurent_unit : IsUnit (ℓ : LaurentPolynomial (k n)) := by
  rw [← map_natCast (LaurentPolynomial.C : k n →+* LaurentPolynomial (k n))]
  exact ((isUnit_iff_ne_zero).mpr (NeZero.ne (ℓ : k n))).map LaurentPolynomial.C

private theorem ellPolynomial_unit : IsUnit (ℓ : (k n)[X]) := by
  rw [← map_natCast (Polynomial.C : k n →+* (k n)[X])]
  exact ((isUnit_iff_ne_zero).mpr (NeZero.ne (ℓ : k n))).map Polynomial.C

variable (originalLisse : IsLisseOfRank (reeKatzAffineSheaf (n := n) ℓ) (D n))

include std originalLisse in
theorem reeKatzDescendedLisse : IsLisseOfRank (signedFourierSheaf (n := n) ℓ) (D n) := by
  letI := fourierDegreeEParameterMap_surjective (k n) n
  letI := fourierDegreeEParameterMap_etale (k n) n
  apply std.descendLisse (fourierDegreeEParameterMap (k n) n) (signedFourierSheaf ℓ) (D n)
  exact isLisseOfRank_of_iso (globalFourierCohomology_degreeEDescentIso (k n) ℓ n 1)
    (std.pullLisse (multiplicativeLineInclusion (k n)) (reeKatzAffineSheaf ℓ) (D n) originalLisse)

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharP Ω 3]
variable (ι : reeLaurentClosure n →+* Ω)

def realizedSignedPointed : ContinuousPointedLisseAction (T ℓ)
    (signedChartCompleteFourierPoint hn ι) (signedFourierSheaf ℓ) (D n) :=
  std.realization (signedChartCompleteFourierPoint hn ι) (signedFourierSheaf ℓ) (D n)
    (ellLaurent_unit (n := n) ℓ) (reeKatzDescendedLisse ℓ std originalLisse)

def realizedSignedFourier :
    SignedFourierStalkMonodromy hn ι ℓ :=
  let f := realizedSignedPointed hn ℓ std originalLisse ι
  ⟨f.action, f.basis, f.continuousEntries, f.atPoint⟩

def realizedOriginalAffine (x : Spec (.of (reeGenericClosure n)) ⟶ actualGm n) :
    ContinuousPointedLisseAction (T ℓ) (reeOriginalFourierPoint x) (reeKatzAffineSheaf ℓ) (D n) :=
  std.realization (reeOriginalFourierPoint x) (reeKatzAffineSheaf ℓ) (D n)
    (ellPolynomial_unit (n := n) ℓ) originalLisse

private theorem autPath_trans {C : Type*} [Category C] {x y z : C} (a : x ≅ y) (b : y ≅ z) :
    (Aut.autMulEquivOfIso (a ≪≫ b)).toMonoidHom =
      (Aut.autMulEquivOfIso b).toMonoidHom.comp (Aut.autMulEquivOfIso a).toMonoidHom := by
  apply MonoidHom.ext
  intro g
  apply Iso.ext
  simp [Aut.autMulEquivOfIso, Category.assoc]

private theorem autPath_refl {C : Type*} [Category C] (x : C) :
    (Aut.autMulEquivOfIso (Iso.refl x)).toMonoidHom = MonoidHom.id _ := by
  apply MonoidHom.ext
  intro g
  apply Iso.ext
  simp [Aut.autMulEquivOfIso]

section Phase
variable (x : Spec (.of (reeGenericClosure n)) ⟶ actualGm n)
variable (hx : x ≫ reeMarkedKummerToFree hn = reeFreeGroupPoint n)

private def firstChartPath :
    finiteEtaleGeometricFiber (x ≫ reeMarkedKummerToFree hn) ≅
      finiteEtaleGeometricFiber (reeFreeLaurentPoint n) :=
  eqToIso (congrArg finiteEtaleGeometricFiber hx) ≪≫ reeGenericLaurentFiberIso n

private def secondChartPath :
    finiteEtaleGeometricFiber (reeFreeLaurentPoint n ≫ reeFreeToSignedFourier hn) ≅
      finiteEtaleGeometricFiber (signedChartCompleteFourierPoint hn ι) :=
  eqToIso (congrArg finiteEtaleGeometricFiber (reeFreeLaurentPoint_toSignedFourier hn)) ≪≫
    finiteEtaleFiberExtensionTransport (signedChartFourierPoint hn) (CommRingCat.ofHom ι)
      (signedChartCompleteFourierPoint hn ι) (signedChartCompleteFourierPoint_fac hn ι)

private theorem chartPathGroups :
    (pullbackWithPath (reeFreeToSignedFourier hn) (reeFreeLaurentPoint n)
      (signedChartCompleteFourierPoint hn ι) (secondChartPath hn ι)).comp
      (pullbackWithPath (reeMarkedKummerToFree hn) x (reeFreeLaurentPoint n) (firstChartPath hn x hx)) =
    (reeSignedCompleteFourierFundamentalMap hn ι).comp (reeMarkedKummerFundamentalMap hn x hx) := by
  unfold pullbackWithPath firstChartPath secondChartPath
  rw [autPath_trans, autPath_trans]
  unfold reeSignedCompleteFourierFundamentalMap reeSignedFourierFundamentalMap
    reeMarkedKummerFundamentalMap reeGenericLaurentFundamentalGroupEquiv
  simp only [MonoidHom.comp_assoc]

/-- The two actions are compared by the Fourier descent isomorphism,
using the same lisse realization as their point sections. -/
theorem realizedFourierComparison :
    Nonempty (Representation.Equiv
      ((realizedSignedFourier hn ℓ std originalLisse ι).global hn ι ℓ |>.comp
        (reeMarkedKummerFundamentalMap hn x hx))
      ((realizedOriginalAffine ℓ std originalLisse x).action.comp
        (reeOriginalFourierFundamentalMap x))) := by
  let p := reeMarkedKummerToFree hn
  let f := reeFreeToSignedFourier hn
  let p' := multiplicativeLineInclusion (k n)
  let f' := reeAffineFourierFrobenius n
  let y := reeFreeLaurentPoint n
  let y' := x ≫ p'
  let z := signedChartCompleteFourierPoint hn ι
  let z' := reeOriginalFourierPoint x
  let A := signedFourierSheaf (n := n) ℓ
  let B := reeKatzAffineSheaf (n := n) ℓ
  have iso := (reeMarkedKummer_affineFourierIso hn ℓ) ≪≫
    (largeCoefficientPullbackCompIso (T ℓ) p' f').app B
  have h := std.twoPullbacks p f p' f' x y y' z z'
    (firstChartPath hn x hx) (Iso.refl _) (secondChartPath hn ι) (Iso.refl _)
    A B (D n) (ellLaurent_unit (n := n) ℓ) (ellPolynomial_unit (n := n) ℓ)
    (reeKatzDescendedLisse ℓ std originalLisse) originalLisse iso
  have hChart := chartPathGroups hn ι x hx
  have hOrig :
      (pullbackWithPath f' y' z' (Iso.refl _)).comp (pullbackWithPath p' x y' (Iso.refl _)) =
        reeOriginalFourierFundamentalMap x := by
    unfold pullbackWithPath
    rw [autPath_refl, autPath_refl, MonoidHom.id_comp, MonoidHom.id_comp]
    rfl
  rw [hChart, hOrig] at h
  exact h

end Phase

end Ree.RationalEquationField
