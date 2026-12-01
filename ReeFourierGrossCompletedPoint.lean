/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeFourierGrossSignedMonodromy
import Mathlib.RepresentationTheory.Basic

/-! Passage to the common algebraically closed geometric coefficient field
of the chart specialization, with its geometric-point action. -/

noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Ree.FourierGrossStalk
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {n : ℕ} (hn : 1 ≤ n) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharP Ω 3]
variable (ι : reeLaurentClosure n →+* Ω)

abbrev signedChartCompleteConstants : Algebra (LaurentTower.Constants n) Ω :=
  (ι.comp (@algebraMap (LaurentTower.Constants n) (reeLaurentClosure n) _ _
    (signedChartLaurentConstants n))).toAlgebra

abbrev signedChartCompleteUnit : Ωˣ := Units.map ι.toMonoidHom (signedChartLaurentUnit hn)

abbrev signedChartCompleteFourierPoint : Spec (.of Ω) ⟶ actualGm n := by
  letI := signedChartCompleteConstants ι
  exact descendedPoint (F := LaurentTower.Constants n) n (signedChartCompleteUnit hn ι)

theorem signedChartCompleteFourierPoint_fac :
    Spec.map (CommRingCat.ofHom ι) ≫ signedChartFourierPoint hn =
      signedChartCompleteFourierPoint hn ι := by
  let k := LaurentTower.Constants n
  letI := signedChartLaurentConstants n
  let φ := algebraMap k (reeLaurentClosure n)
  let u := signedChartLaurentUnit hn
  let d := q n * (q n - 1)
  have h : ι.comp (LaurentPolynomial.eval₂ φ (u ^ d)) =
      LaurentPolynomial.eval₂ (ι.comp φ) ((Units.map ι.toMonoidHom u) ^ d) := by
    rw [laurentEval_postcompose, map_pow]
  change Spec.map (CommRingCat.ofHom ι) ≫
      Spec.map (CommRingCat.ofHom (LaurentPolynomial.eval₂ φ (u ^ d))) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, h]
  rfl

omit [IsAlgClosed Ω] [CharP Ω 3] in
private theorem completeSpecInertia_square (g : ReeLaurentAbsoluteGaloisGroup n) (σ : Ω ≃+* Ω)
    (he : ∀ x, σ (ι x) = ι (g x)) :
    (Scheme.Spec.mapIso σ.toCommRingCatIso.op).hom ≫ Spec.map (CommRingCat.ofHom ι) =
      Spec.map (CommRingCat.ofHom ι) ≫ (reeLaurentGaloisSpecIso n g).hom := by
  have h : σ.toRingHom.comp ι = ι.comp g.toRingHom := RingHom.ext he
  change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ Spec.map (CommRingCat.ofHom ι) =
      Spec.map (CommRingCat.ofHom ι) ≫ Spec.map (CommRingCat.ofHom g.toRingHom)
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

theorem signedChartCompleteFourierPoint_fixed (g : ReeLaurentAbsoluteGaloisGroup n) (σ : Ω ≃+* Ω)
    (he : ∀ x, σ (ι x) = ι (g x)) :
    (Scheme.Spec.mapIso σ.toCommRingCatIso.op).hom ≫ signedChartCompleteFourierPoint hn ι =
      signedChartCompleteFourierPoint hn ι := by
  rw [← signedChartCompleteFourierPoint_fac hn ι, ← Category.assoc,
    completeSpecInertia_square ι g σ he, Category.assoc, signedChartFourierPoint_fixed hn g]

/-- This is the global geometric map at the exact point over the completed
geometric coefficient field, with the same scheme parameters. -/
def reeSignedCompleteFourierFundamentalMap :
    reeFreeGeometricFundamentalGroup n →* FiniteEtaleFundamentalGroup (signedChartCompleteFourierPoint hn ι) :=
  (Aut.autMulEquivOfIso (finiteEtaleFiberExtensionTransport
    (signedChartFourierPoint hn) (CommRingCat.ofHom ι)
    (signedChartCompleteFourierPoint hn ι) (signedChartCompleteFourierPoint_fac hn ι))).toMonoidHom.comp
      (reeSignedFourierFundamentalMap hn)

theorem reeSignedCompleteFourierFundamentalMap_inertia
    (g : ReeLaurentAbsoluteGaloisGroup n) (σ : Ω ≃+* Ω)
    (he : ∀ x, σ (ι x) = ι (g x)) :
    reeSignedCompleteFourierFundamentalMap hn ι (reeLaurentInertiaToGlobalFundamentalGroup n g) =
      finiteEtaleFiberPrecompose (signedChartCompleteFourierPoint hn ι)
        (Scheme.Spec.mapIso σ.toCommRingCatIso.op)
        (signedChartCompleteFourierPoint_fixed hn ι g σ he) := by
  unfold reeSignedCompleteFourierFundamentalMap
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, reeSignedFourierFundamentalMap_inertia]
  exact markedFieldExtension_precompose _ _ _ (signedChartCompleteFourierPoint_fac hn ι)
    _ _ (signedChartFourierPoint_fixed hn g) _ (completeSpecInertia_square ι g σ he)

/-- The Fourier monodromy transported to the global free Ree quotient. -/
def reeSignedFourierRepresentation {T V : Type*} [Field T] [AddCommGroup V] [Module T V]
    (r : Representation T (FiniteEtaleFundamentalGroup (signedChartCompleteFourierPoint hn ι)) V) :
    Representation T (reeFreeGeometricFundamentalGroup n) V :=
  r.comp (reeSignedCompleteFourierFundamentalMap hn ι)

theorem reeSignedFourierRepresentation_inertia
    {T V : Type*} [Field T] [AddCommGroup V] [Module T V]
    (r : Representation T (FiniteEtaleFundamentalGroup (signedChartCompleteFourierPoint hn ι)) V)
    (g : ReeLaurentAbsoluteGaloisGroup n) (σ : Ω ≃+* Ω)
    (he : ∀ x, σ (ι x) = ι (g x)) :
    (reeSignedFourierRepresentation hn ι r).comp (reeLaurentInertiaToGlobalFundamentalGroup n) g =
      r (finiteEtaleFiberPrecompose (signedChartCompleteFourierPoint hn ι)
        (Scheme.Spec.mapIso σ.toCommRingCatIso.op)
        (signedChartCompleteFourierPoint_fixed hn ι g σ he)) :=
  congrArg r (reeSignedCompleteFourierFundamentalMap_inertia hn ι g σ he)

end Ree.RationalEquationField
