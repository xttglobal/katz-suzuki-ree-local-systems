/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.OriginalLocalFourierNativeProductDeckCohomology
public import Ree.OriginalLocalFourierQuadraticLaurentCoefficient
public import Ree.OriginalLocalFourierLaurentCubicOpen
public import Ladic.PrimeASCoverBaseChange

/-! The original local quadratic-times-cubic product torsor is the
Artin–Schreier cover of the original quadratic phase on the Laurent x-line.
The isomorphism is constructed by scheme pullbacks, the quadratic torsor
coordinate W=x²/s, and coefficient base change. -/

@[expose] public noncomputable section
namespace Ree
open Polynomial Ladic CategoryTheory Limits AlgebraicGeometry
open scoped LaurentPolynomial
variable {K : Type} [Field K] [CharP K 3]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def originalLocalFourierLaurentCubicBaseChangeIso (n : ℕ) (s : Kˣ) :
    primeASCover 3 (Polynomial.toLaurent (quadraticLocalCubicPhase n (s : K))) ≅
      pullback (primeASCoverMap 3 (Polynomial.toLaurent (descentPhase n (s : K))))
        (originalLocalFourierQuadraticLaurentMorphism s) := by
  letI : Algebra (LaurentPolynomial K) (LaurentPolynomial K) :=
    (originalLocalFourierQuadraticLaurentMap s).toAlgebra
  let f := Polynomial.toLaurent (descentPhase n (s : K))
  have e := primeASCoverBaseChangeIso 3 (B := LaurentPolynomial K) f
  change primeASCover 3 (originalLocalFourierQuadraticLaurentMap s f) ≅
    pullback (primeASCoverMap 3 f) (originalLocalFourierQuadraticLaurentMorphism s) at e
  exact eqToIso (congrArg (primeASCover 3) (originalLocalFourierQuadraticLaurentPhase n s).symm) ≪≫ e

def originalLocalFourierQuadraticPullbackIso (n : ℕ) (s : Kˣ) :
    pullback (originalLocalFourierQuadraticLaurentMorphism s)
      (primeASCoverMap 3 (Polynomial.toLaurent (descentPhase n (s : K)))) ≅
    pullback (quadraticKummerCoverMap (laurentConstantUnit s * multiplicativeCoordinate K))
      (primeASCoverMap 3 (Polynomial.toLaurent (descentPhase n (s : K)))) := by
  let e := originalLocalFourierQuadraticLaurentCoverIso s
  let q := quadraticKummerCoverMap (laurentConstantUnit s * multiplicativeCoordinate K)
  let c := primeASCoverMap 3 (Polynomial.toLaurent (descentPhase n (s : K)))
  let g := originalLocalFourierQuadraticLaurentMorphism s
  exact asIso (pullback.map g c q c e.hom (𝟙 _) (𝟙 _)
    (by
      change originalLocalFourierQuadraticLaurentMorphism s ≫ 𝟙 _ =
        (originalLocalFourierQuadraticLaurentCoverIso s).hom ≫
          quadraticKummerCoverMap (laurentConstantUnit s * multiplicativeCoordinate K)
      exact (Category.comp_id _).trans
        (originalLocalFourierQuadraticLaurentCoverIso_projection s).symm)
    (by simp only [Category.comp_id, Category.id_comp]))

def originalLocalFourierProductLaurentCubicIso (n : ℕ) (s : Kˣ) :
    primeASCover 3 (Polynomial.toLaurent (quadraticLocalCubicPhase n (s : K))) ≅
      (originalLocalFourierProductCover n s).left :=
  originalLocalFourierLaurentCubicBaseChangeIso n s ≪≫
    pullbackSymmetry _ _ ≪≫ originalLocalFourierQuadraticPullbackIso n s ≪≫
      (proetaleProdIsoPullback
        (quadraticKummerProetaleObject (laurentConstantUnit s * multiplicativeCoordinate K))
        (primeASProetaleObject 3 (Polynomial.toLaurent (descentPhase n (s : K))))).symm

def originalLocalFourierProductProperCommonOpenIso (n : ℕ) (s : Kˣ) :
    (originalLocalFourierProductCover n s).left ≅ InfinityChart.overlap n (s : K) :=
  (originalLocalFourierProductLaurentCubicIso n s).symm ≪≫
    InfinityChart.originalFourierLaurentCubicOpenIso n (s : K)

end Ree
