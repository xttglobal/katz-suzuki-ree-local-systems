/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.OriginalFourierProductCoverCharacterCohomology
public import Ree.LocalCharacterSummands
public import Ladic.CoveringModuleLiftNativeDeckCovariance

/-! The full original local Fourier tensor cohomology maps into the geometric
quadratic-times-cubic product-cover cohomology. Every
coefficient-unit-forward deck element acts by the inverse original chosen
product character. This retains both coefficient factors, the original scalar
s, parameter n, and original compactification in all degrees. -/

@[expose] public noncomputable section
namespace Ree
open Polynomial CategoryTheory AlgebraicGeometry Ladic
variable {K : Type} [Field K] [CharP K 3]
variable (ℓ : ℕ) [Fact ℓ.Prime]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def originalLocalFourierProductCover (n : ℕ) (s : Kˣ) :
    (Spec (.of (LaurentPolynomial K))).ProEt :=
  quadraticKummerProetaleObject (laurentConstantUnit s * multiplicativeCoordinate K) ⨯
    primeASProetaleObject 3 (Polynomial.toLaurent (descentPhase n (s : K)))

def originalLocalFourierProductCoverAction (n : ℕ) (s : Kˣ) :
    OriginalFourierCoverGroup →* Aut (originalLocalFourierProductCover n s) :=
  productTorsorDeckAction
    (quadraticKummerProetaleAction (laurentConstantUnit s * multiplicativeCoordinate K))
    (primeASProetaleAction 3 (Polynomial.toLaurent (descentPhase n (s : K))))

def originalLocalFourierProductCover_integrandIso (n : ℕ) (s : Kˣ) :
    localTensorSheaf ℓ n s ≅ liftCoefficientModule
      (characterSheaf (originalLocalFourierProductCoverAction n s)
        (originalFourierProductCharacter ℓ)) :=
  productTorsorCharacterTensorIso
    (quadraticKummerProetaleAction (laurentConstantUnit s * multiplicativeCoordinate K))
    (primeASProetaleAction 3 (Polynomial.toLaurent (descentPhase n (s : K))))
    (quadraticSignCharacter (primeCoefficientField 3 ℓ)) (primeCoefficientCharacter 3 ℓ)
    (quadraticKummerProetaleObject_coversTop (laurentConstantUnit s * multiplicativeCoordinate K))
    (primeASProetaleObject_coversTop 3 (Polynomial.toLaurent (descentPhase n (s : K))))

def originalLocalFourierLargeCoverCohomologyFunctor (degree : ℕ) :=
  reeLocalCoefficientCohomologyFunctor (K := K) ℓ degree

def originalLocalFourierCoverCohomologyFunctor (degree : ℕ) :=
  coefficientModuleLiftFunctor (Spec (.of (LaurentPolynomial K))) (primeCoefficientField 3 ℓ) ⋙
    originalLocalFourierLargeCoverCohomologyFunctor (K := K) ℓ degree

instance originalLocalFourierCoverCohomologyFunctor_additive (degree : ℕ) :
    (originalLocalFourierCoverCohomologyFunctor (K := K) ℓ degree).Additive := by
  unfold originalLocalFourierCoverCohomologyFunctor originalLocalFourierLargeCoverCohomologyFunctor
  infer_instance

def originalLocalFourierCohomology_productCharacterIso (n : ℕ) (s : Kˣ) (degree : ℕ) :
    (reeLocalCoefficientCohomologyFunctor ℓ degree).obj (localTensorSheaf ℓ n s) ≅
      additiveCharacterSummand (originalLocalFourierProductCoverAction n s)
        (originalFourierProductCharacter ℓ) (originalLocalFourierCoverCohomologyFunctor ℓ degree) :=
  (reeLocalCoefficientCohomologyFunctor ℓ degree).mapIso
      (originalLocalFourierProductCover_integrandIso ℓ n s) ≪≫
    characterSheafAdditiveIso (originalLocalFourierProductCoverAction n s)
      (originalFourierProductCharacter ℓ) (originalLocalFourierCoverCohomologyFunctor ℓ degree)

def originalLocalFourierNativeProductCoverCoefficient (n : ℕ) (s : Kˣ) :=
  (largeCoefficientPushforward (primeCoefficientField 3 ℓ)
    (originalLocalFourierProductCover n s).hom).obj
      (SheafOfModules.unit (largeCoefficientRing (originalLocalFourierProductCover n s).left
        (primeCoefficientField 3 ℓ)))

def originalLocalFourierNativeProductCoverCohomology (n : ℕ) (s : Kˣ) (degree : ℕ) :=
  (originalLocalFourierLargeCoverCohomologyFunctor ℓ degree).obj
    (originalLocalFourierNativeProductCoverCoefficient ℓ n s)

def originalLocalFourierNativeProductCoverCohomologyIso (n : ℕ) (s : Kˣ) (degree : ℕ) :
    (originalLocalFourierCoverCohomologyFunctor ℓ degree).obj
      (coveringModule (coefficientRing (Spec (.of (LaurentPolynomial K)))
        (primeCoefficientField 3 ℓ)) (originalLocalFourierProductCover n s)) ≅
    originalLocalFourierNativeProductCoverCohomology ℓ n s degree := by
  let H := originalLocalFourierLargeCoverCohomologyFunctor (K := K) ℓ degree
  let e := coveringLiftNativeUnitIso (primeCoefficientField 3 ℓ)
    (originalLocalFourierProductCover n s)
  refine {
    hom := H.map e.hom
    inv := H.map e.inv
    hom_inv_id := ?_
    inv_hom_id := ?_ }
  · exact (H.map_comp e.hom e.inv).symm.trans
      ((congrArg H.map e.hom_inv_id).trans (H.map_id _))
  · exact (H.map_comp e.inv e.hom).symm.trans
      ((congrArg H.map e.inv_hom_id).trans (H.map_id _))

def originalLocalFourierNativeProductCharacterι (n : ℕ) (s : Kˣ) (degree : ℕ) :
    (reeLocalCoefficientCohomologyFunctor ℓ degree).obj (localTensorSheaf ℓ n s) ⟶
      originalLocalFourierNativeProductCoverCohomology ℓ n s degree :=
  (originalLocalFourierCohomology_productCharacterIso ℓ n s degree).hom ≫
    additiveCharacterSummandι (originalLocalFourierProductCoverAction n s)
      (originalFourierProductCharacter ℓ) (originalLocalFourierCoverCohomologyFunctor ℓ degree) ≫
    (originalLocalFourierNativeProductCoverCohomologyIso ℓ n s degree).hom

def originalLocalFourierNativeProductDeckMap (n : ℕ) (s : Kˣ) (degree : ℕ) (g : OriginalFourierCoverGroup) :
    originalLocalFourierNativeProductCoverCohomology ℓ n s degree ⟶
      originalLocalFourierNativeProductCoverCohomology ℓ n s degree :=
  (originalLocalFourierLargeCoverCohomologyFunctor ℓ degree).map
    (coefficientUnitCompositeForward (primeCoefficientField 3 ℓ)
      (originalLocalFourierProductCoverAction n s g).inv.left
      (originalLocalFourierProductCover n s).hom (originalLocalFourierProductCover n s).hom
      (originalLocalFourierProductCoverAction n s g).inv.w)

def originalLocalFourierNativeProductInverseCharacterMap
    (n : ℕ) (s : Kˣ) (degree : ℕ) (g : OriginalFourierCoverGroup) :
    originalLocalFourierNativeProductCoverCohomology ℓ n s degree ⟶
      originalLocalFourierNativeProductCoverCohomology ℓ n s degree :=
  (originalLocalFourierLargeCoverCohomologyFunctor ℓ degree).map
    (coefficientScalar (originalLocalFourierNativeProductCoverCoefficient ℓ n s)
      (ULift.up (↑(originalFourierProductCharacter ℓ g)⁻¹ : primeCoefficientField 3 ℓ)))

theorem originalLocalFourierNativeProductCharacter_action
    (n : ℕ) (s : Kˣ) (degree : ℕ) (g : OriginalFourierCoverGroup) :
    originalLocalFourierNativeProductCharacterι ℓ n s degree ≫
      originalLocalFourierNativeProductDeckMap ℓ n s degree g =
    originalLocalFourierNativeProductCharacterι ℓ n s degree ≫
      originalLocalFourierNativeProductInverseCharacterMap ℓ n s degree g := by
  let U := originalLocalFourierProductCover n s
  let L := primeCoefficientField 3 ℓ
  let F := originalLocalFourierCoverCohomologyFunctor (K := K) ℓ degree
  let H := originalLocalFourierLargeCoverCohomologyFunctor (K := K) ℓ degree
  let C := coveringModule (coefficientRing (Spec (.of (LaurentPolynomial K))) L) U
  let e := originalLocalFourierNativeProductCoverCohomologyIso (K := K) ℓ n s degree
  let P := (originalLocalFourierCohomology_productCharacterIso ℓ n s degree).hom ≫
    additiveCharacterSummandι (originalLocalFourierProductCoverAction n s)
      (originalFourierProductCharacter ℓ) F
  let d := (coveringGroupAction (coefficientRing (Spec (.of (LaurentPolynomial K))) L)
    U (originalLocalFourierProductCoverAction n s) g).hom
  let c : L := ↑(originalFourierProductCharacter ℓ g)⁻¹
  have hd : F.map d ≫ e.hom = e.hom ≫
      originalLocalFourierNativeProductDeckMap ℓ n s degree g := by
    change H.map ((coefficientModuleLiftFunctor _ L).map d) ≫
        H.map (coveringLiftNativeUnitIso L U).hom =
      H.map (coveringLiftNativeUnitIso L U).hom ≫
        H.map (coefficientUnitCompositeForward L
          (originalLocalFourierProductCoverAction n s g).inv.left U.hom U.hom
          (originalLocalFourierProductCoverAction n s g).inv.w)
    rw [← H.map_comp, ← H.map_comp]
    apply congrArg H.map
    exact coveringLiftNativeUnitIso_deck L U (originalLocalFourierProductCoverAction n s g).inv
  have hc : F.map (coefficientScalar C c) ≫ e.hom = e.hom ≫
      originalLocalFourierNativeProductInverseCharacterMap ℓ n s degree g := by
    change H.map ((coefficientModuleLiftFunctor _ L).map (coefficientScalar C c)) ≫
        H.map (coveringLiftNativeUnitIso L U).hom =
      H.map (coveringLiftNativeUnitIso L U).hom ≫ H.map (coefficientScalar _ (ULift.up c))
    rw [← H.map_comp, ← H.map_comp]
    exact congrArg H.map (coveringLiftNativeUnitIso_scalar L U c)
  have hχ : P ≫ F.map d = P ≫ F.map (coefficientScalar C c) := by
    have h : additiveCharacterSummandι (originalLocalFourierProductCoverAction n s)
        (originalFourierProductCharacter ℓ) F ≫ F.map d =
      additiveCharacterSummandι (originalLocalFourierProductCoverAction n s)
        (originalFourierProductCharacter ℓ) F ≫ F.map (coefficientScalar C c) :=
      additiveCharacterSummand_character (originalLocalFourierProductCoverAction n s)
        (originalFourierProductCharacter ℓ) F g
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun f =>
        (originalLocalFourierCohomology_productCharacterIso ℓ n s degree).hom ≫ f) h).trans
        (Category.assoc _ _ _).symm)

  change (P ≫ e.hom) ≫ _ = (P ≫ e.hom) ≫ _
  calc
    (P ≫ e.hom) ≫ originalLocalFourierNativeProductDeckMap ℓ n s degree g =
        (P ≫ F.map d) ≫ e.hom := by rw [Category.assoc, ← hd, ← Category.assoc]
    _ = (P ≫ F.map (coefficientScalar C c)) ≫ e.hom :=
      congrArg (fun f => f ≫ e.hom) hχ
    _ = (P ≫ e.hom) ≫ originalLocalFourierNativeProductInverseCharacterMap ℓ n s degree g := by
      rw [Category.assoc, hc, ← Category.assoc]

instance originalLocalFourierNativeProductCharacterι_mono (n : ℕ) (s : Kˣ) (degree : ℕ) :
    Mono (originalLocalFourierNativeProductCharacterι ℓ n s degree) := by
  haveI : Mono (additiveCharacterSummandι (originalLocalFourierProductCoverAction n s)
      (originalFourierProductCharacter ℓ) (originalLocalFourierCoverCohomologyFunctor ℓ degree)) := by
    unfold additiveCharacterSummandι invariantSheafι
    infer_instance
  unfold originalLocalFourierNativeProductCharacterι
  infer_instance

end Ree
