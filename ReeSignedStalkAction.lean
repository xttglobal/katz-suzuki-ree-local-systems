/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeFourierGrossActualStalkAction
import ReeFourierGrossActualMonodromy

/-! The original character stalk on the completed signed Gross branch. Its
semilinear lift uses the ratio of the local Fourier parameters. -/
noncomputable section
namespace Ree.RationalEquationField
open AlgebraicGeometry CategoryTheory Ladic Ree.LaurentTower Ree.FourierGrossStalk
open Katz.GaussChartSpecialization
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {n : ℕ} (hn : 1 ≤ n) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharP Ω 3]
variable (ι : reeLaurentClosure n →+* Ω)
variable (g : ReeLaurentAbsoluteGaloisGroup n) (σ : Ω ≃+* Ω)
variable (he : ∀ x, σ (ι x) = ι (g x))
local notation "s" => signedChartCompleteUnit hn ι

def signedInertiaScale : Ωˣ := Units.map σ.toRingHom.toMonoidHom s / s

theorem signedInertiaScale_input :
    σ (s : Ω) = ((signedInertiaScale hn ι σ * s : Ωˣ) : Ω) :=
  congrArg Units.val (div_mul_cancel (Units.map σ.toRingHom.toMonoidHom s) s).symm

include he in
theorem signedInertiaScale_power : signedInertiaScale hn ι σ ^ (q n - 1) = 1 := by
  let u := signedChartLaurentUnit hn
  let t := originalBranchLaurentParameter hn
  have hu : (u : reeLaurentClosure n) ^ (q n - 1) =
      algebraMap (LaurentTower.Base n) (reeLaurentClosure n) t := by
    rw [IsScalarTower.algebraMap_apply (LaurentTower.Base n) (LaurentTower.Extension n) (reeLaurentClosure n)]
    change (algebraMap (LaurentTower.Extension n) (reeLaurentClosure n)
      (signedChartCompletedTower hn (originalClusterS n))) ^ _ = _
    rw [← map_pow, signedChartCompletedTower_input]
  rw [signedInertiaScale, div_pow]
  apply div_eq_one.mpr
  apply Units.ext
  simp only [Units.val_pow_eq_pow_val, Units.coe_map]
  change (σ (ι (u : reeLaurentClosure n))) ^ (q n - 1) = (ι (u : reeLaurentClosure n)) ^ (q n - 1)
  rw [← map_pow, ← map_pow, hu, he, g.commutes]

include he in
theorem signedInertia_constants (z : Constants n) :
    letI := signedChartCompleteConstants ι
    σ (algebraMap (Constants n) Ω z) = algebraMap (Constants n) Ω z := by
  change σ (ι (reeEquationToLaurentClosure n (algebraMap (Constants n) (embeddedField n) z))) = _
  rw [he, ← reeLaurentInertiaQuotient_action]
  rw [(matrixFieldAction n (matrixGroupBorel n (reeLaurentInertiaQuotient n g))).commutes z]
  rfl

variable (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : Ω)]
variable (compare : RelativeProductCompactBaseChange ℓ (primeCoefficientField 3 ℓ))

abbrev signedChartFillingIso := by
  letI := signedChartCompleteConstants ι
  exact originalStalk_fillingIso (F := Constants n) n ℓ s compare

theorem signedChartStalk_compactInertia :
    let E := primeCoefficientField 3 ℓ
    let η := signedInertiaScale hn ι σ
    let j := originalGeometryFibreOpen n (s : Ω) (signedChartCompleteUnit hn ι).ne_zero
    let b := signedChartCompleteFourierPoint hn ι
    let aσ := Scheme.Spec.mapIso σ.toCommRingCatIso.op
    ∃ a : CompactPairAut j,
      a.affine.hom = Spec.map (CommRingCat.ofHom (originalGeometryProductRingAction n σ s η
        (signedInertiaScale_input hn ι σ) (signedInertiaScale_power hn ι g σ he)).toRingHom) ∧
      FillingCompatible (Suzuki.pointSections E b) (signedChartFillingIso hn ι ℓ compare)
        (Suzuki.pointSectionsAction E b aσ.hom (signedChartCompleteFourierPoint_fixed hn ι g σ he))
        (fun z : originalCharacter n ℓ s => (z : CompactHOne E j)) (compactHOneAction E a) := by
  letI := signedChartCompleteConstants ι
  exact originalStalk_actualInertia (F := Constants n) n s (signedInertiaScale hn ι σ) σ
    (signedInertiaScale_input hn ι σ) (signedInertiaScale_power hn ι g σ he) ℓ
    (signedInertia_constants ι g σ he) compare

end Ree.RationalEquationField
