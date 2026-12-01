/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeFourierGrossOrbitPoint
import Ree.ActualLaurentInertiaGlobalDiagram

/-! The global geometric representation and the signed Laurent chart
representation restrict along the same fundamental-group map. -/

noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Ree.FourierGrossStalk
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

private theorem transportPrecompose {X : Scheme} {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (x y : Spec (.of Ω) ⟶ X) (hxy : x = y)
    (a : Spec (.of Ω) ≅ Spec (.of Ω))
    (hx : a.hom ≫ x = x) (hy : a.hom ≫ y = y) :
    (Aut.autMulEquivOfIso (eqToIso (congrArg finiteEtaleGeometricFiber hxy)))
      (finiteEtaleFiberPrecompose x a hx) = finiteEtaleFiberPrecompose y a hy := by
  subst y
  apply Iso.ext
  simp [Aut.autMulEquivOfIso]

abbrev signedChartFourierPoint {n : ℕ} (hn : 1 ≤ n) :
    Spec (.of (reeLaurentClosure n)) ⟶ actualGm n := by
  letI := signedChartLaurentConstants n
  exact descendedPoint (F := LaurentTower.Constants n) n (signedChartLaurentUnit hn)

def reeFreeToSignedFourier {n : ℕ} (hn : 1 ≤ n) :
    (reeFreeBaseOpen n).toScheme ⟶ actualGm n :=
  (originalOrbitBranchGmIso hn).hom ≫ grossToFourierParameter n (-1)

abbrev reeFreeLaurentPoint (n : ℕ) := reeFreeFiberBasePoint n (reeLaurentFreePoint n)

theorem reeFreeLaurentPoint_toSignedFourier {n : ℕ} (hn : 1 ≤ n) :
    reeFreeLaurentPoint n ≫ reeFreeToSignedFourier hn = signedChartFourierPoint hn := by
  change (reeLaurentFreePoint n ≫ reeFreeCover n) ≫
      ((originalOrbitBranchGmIso hn).hom ≫ grossToFourierParameter n (-1)) = _
  rw [Category.assoc, ← Category.assoc (reeFreeCover n), ← Category.assoc (reeLaurentFreePoint n)]
  exact reeOrbitBranchLaurentPoint_toFourier hn

theorem signedChartFourierPoint_fixed {n : ℕ} (hn : 1 ≤ n)
    (g : ReeLaurentAbsoluteGaloisGroup n) :
    (reeLaurentGaloisSpecIso n g).hom ≫ signedChartFourierPoint hn = signedChartFourierPoint hn := by
  rw [← reeFreeLaurentPoint_toSignedFourier hn, ← Category.assoc,
    reeLaurentGaloisSpecIso_freeBase n g]

/-- This is finite étale pullback from the free open of the original
equation quotient, after the signed marked coordinate and q-power map. -/
def reeSignedFourierFundamentalMap {n : ℕ} (hn : 1 ≤ n) :
    reeFreeGeometricFundamentalGroup n →* FiniteEtaleFundamentalGroup (signedChartFourierPoint hn) :=
  (Aut.autMulEquivOfIso (eqToIso (congrArg finiteEtaleGeometricFiber
    (reeFreeLaurentPoint_toSignedFourier hn)))).toMonoidHom.comp
      ((finiteEtaleBaseChangeFundamentalGroupMap (reeFreeToSignedFourier hn)
        (reeFreeLaurentPoint n)).comp (reeGenericLaurentFundamentalGroupEquiv n).toMonoidHom)

theorem reeSignedFourierFundamentalMap_inertia {n : ℕ} (hn : 1 ≤ n)
    (g : ReeLaurentAbsoluteGaloisGroup n) :
    reeSignedFourierFundamentalMap hn (reeLaurentInertiaToGlobalFundamentalGroup n g) =
      finiteEtaleFiberPrecompose (signedChartFourierPoint hn) (reeLaurentGaloisSpecIso n g)
        (signedChartFourierPoint_fixed hn g) := by
  let e := reeGenericLaurentFundamentalGroupEquiv n
  let f := reeFreeToSignedFourier hn
  let x := reeFreeLaurentPoint n
  let b := signedChartFourierPoint hn
  let a := reeLaurentGaloisSpecIso n g
  let h := reeFreeLaurentPoint_toSignedFourier hn
  let t := Aut.autMulEquivOfIso (eqToIso (congrArg finiteEtaleGeometricFiber h))
  change t (finiteEtaleBaseChangeFundamentalGroupMap f x
    (e (e.symm (reeLaurentInertiaToFundamentalGroup n g)))) = _
  rw [e.apply_symm_apply]
  have hx : a.hom ≫ x = x := reeLaurentGaloisSpecIso_freeBase n g
  change t (finiteEtaleBaseChangeFundamentalGroupMap f x (finiteEtaleFiberPrecompose x a hx)) = _
  rw [finiteEtaleBaseChangeFundamentalGroupMap_precompose]
  exact transportPrecompose (x ≫ f) b h a _ (signedChartFourierPoint_fixed hn g)

/-- Transport to the complete geometric field used by the chart reductions.
The same absolute inertia element uses the same finite Borel label. -/
theorem signedChartTowerInCompleteField_inertia {n : ℕ} (hn : 1 ≤ n)
    {Ω : Type} [Field Ω] (ι : reeLaurentClosure n →+* Ω)
    (g : ReeLaurentAbsoluteGaloisGroup n) (σ : Ω ≃+* Ω)
    (h : ∀ x, σ (ι x) = ι (g x)) (x : LaurentTower.Extension n) :
    σ ((ι.comp (signedChartTowerInLaurentClosure hn)) x) =
      (ι.comp (signedChartTowerInLaurentClosure hn))
        (LaurentTower.borelGaloisEquiv n (reeLaurentInertiaQuotient n g) x) :=
  (h (signedChartTowerInLaurentClosure hn x)).trans
    (congrArg ι (signedChartTowerInLaurentClosure_inertia hn g x))

end Ree.RationalEquationField
