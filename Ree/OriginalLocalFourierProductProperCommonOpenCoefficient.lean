/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.OriginalLocalFourierProductLaurentCubicCover
public import Ree.OriginalLocalFourierNativeProperOverlapCoefficient

/-! The original BOTH-factor product cover identifies with the proper
curve common open over the same original W-coordinate. Its structure-map
equations give the internal coefficient isomorphism. Proper unit negative
action, cohomological specialization and rank remain separate
requirements. -/

@[expose] public noncomputable section
namespace Ree
open Polynomial Ladic CategoryTheory Limits AlgebraicGeometry
open scoped LaurentPolynomial
variable {K : Type} [Field K] [CharP K 3]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem originalFourierLaurentCubicSourceQuotientSpec_eq (n : ℕ) (s : Kˣ) :
    Spec.map (CommRingCat.ofHom
      (InfinityChart.originalFourierLaurentCubicSourceQuotientRingHom n s)) =
    primeASCoverMap 3 (Polynomial.toLaurent (quadraticLocalCubicPhase n (s : K))) ≫
      originalLocalFourierQuadraticLaurentMorphism s :=
  (nativeSpecRingComposite (originalLocalFourierQuadraticLaurentMap s)
    (algebraMap (LaurentPolynomial K)
      (PrimeASAlgebra 3 (Polynomial.toLaurent (quadraticLocalCubicPhase n (s : K)))))).symm

theorem originalFourierProperOverlapQuotientSpec_projection (n : ℕ) (s : Kˣ) :
    (InfinityChart.originalFourierLaurentCubicOpenIso n (s : K)).inv ≫
      Spec.map (CommRingCat.ofHom
        (InfinityChart.originalFourierLaurentCubicSourceQuotientRingHom n s)) =
    Spec.map (CommRingCat.ofHom
      (InfinityChart.originalFourierProperOverlapQuotientRingHom n s)) := by
  change Spec.map (CommRingCat.ofHom
      (InfinityChart.originalFourierLaurentCubicOpenAlgebraEquiv n (s : K)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom
        (InfinityChart.originalFourierLaurentCubicSourceQuotientRingHom n s)) = _
  exact (nativeSpecRingComposite
      (InfinityChart.originalFourierLaurentCubicSourceQuotientRingHom n s)
      (InfinityChart.originalFourierLaurentCubicOpenAlgebraEquiv n (s : K)).toRingHom).trans
    (congrArg (fun f => Spec.map (CommRingCat.ofHom f))
      (InfinityChart.originalFourierProperOverlapQuotientRingHom_comparison n s))

private theorem primeASPhaseCast_projection {A : Type} [CommRing A]
    (f g : A) (h : f = g) :
    (eqToIso (congrArg (primeASCover 3) h)).hom ≫ primeASCoverMap 3 g =
      primeASCoverMap 3 f := by
  cases h
  exact Category.id_comp _

theorem originalLocalFourierLaurentCubicBaseChangeIso_projection
    (n : ℕ) (s : Kˣ) :
    (originalLocalFourierLaurentCubicBaseChangeIso n s).hom ≫ pullback.snd _ _ =
      primeASCoverMap 3 (Polynomial.toLaurent (quadraticLocalCubicPhase n (s : K))) := by
  letI : Algebra (LaurentPolynomial K) (LaurentPolynomial K) :=
    (originalLocalFourierQuadraticLaurentMap s).toAlgebra
  let f := Polynomial.toLaurent (descentPhase n (s : K))
  let h := (originalLocalFourierQuadraticLaurentPhase n s).symm
  let c := eqToIso (congrArg (primeASCover 3) h)
  change (c.hom ≫ (primeASCoverBaseChangeIso 3 (B := LaurentPolynomial K) f).hom) ≫
      pullback.snd _ _ = _
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun q => c.hom ≫ q)
      (primeASCoverBaseChangeIso_snd 3 (B := LaurentPolynomial K) f)).trans
        (primeASPhaseCast_projection _ _ h))

theorem originalLocalFourierProductLaurentCubicIso_projection
    (n : ℕ) (s : Kˣ) :
    (originalLocalFourierProductLaurentCubicIso n s).hom ≫
      (originalLocalFourierProductCover n s).hom =
    Spec.map (CommRingCat.ofHom (InfinityChart.originalFourierLaurentCubicSourceQuotientRingHom n s)) := by
  let U := quadraticKummerProetaleObject (laurentConstantUnit s * multiplicativeCoordinate K)
  let V := primeASProetaleObject 3 (Polynomial.toLaurent (descentPhase n (s : K)))
  let p := proetaleProdIsoPullback U V
  let g := originalLocalFourierQuadraticLaurentMorphism s
  let c := V.hom
  let q := U.hom
  let b := originalLocalFourierQuadraticPullbackIso n s
  let a := originalLocalFourierLaurentCubicBaseChangeIso n s
  have hp : p.hom ≫ pullback.fst q c ≫ q = (U ⨯ V).hom := by
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun f => f ≫ q) (proetaleProdIsoPullback_hom_fst U V)).trans
        (prod.fst : U ⨯ V ⟶ U).w)
  have hi : p.inv ≫ (U ⨯ V).hom = pullback.fst q c ≫ q := by
    calc
      _ = p.inv ≫ (p.hom ≫ (pullback.fst q c ≫ q)) :=
        congrArg (fun f => p.inv ≫ f) hp.symm
      _ = _ := Iso.inv_hom_id_assoc p _
  have hb : b.hom ≫ pullback.fst q c ≫ q = pullback.fst g c ≫ g := by
    dsimp only [b, originalLocalFourierQuadraticPullbackIso, asIso_hom]
    exact (pullback.lift_fst_assoc _ _ _ _).trans
      ((Category.assoc _ _ _).trans
        (congrArg (fun f => pullback.fst g c ≫ f)
          (originalLocalFourierQuadraticLaurentCoverIso_projection s)))
  change (a.hom ≫ (pullbackSymmetry _ _).hom ≫ b.hom ≫ p.inv) ≫
      (U ⨯ V).hom = _
  calc
    _ = a.hom ≫ (pullbackSymmetry _ _).hom ≫ b.hom ≫
        (pullback.fst q c ≫ q) := by
      simp only [Category.assoc]
      exact congrArg (fun f => a.hom ≫ (pullbackSymmetry _ _).hom ≫ b.hom ≫ f) hi
    _ = a.hom ≫ (pullbackSymmetry _ _).hom ≫ (pullback.fst g c ≫ g) :=
      congrArg (fun f => a.hom ≫ (pullbackSymmetry _ _).hom ≫ f) hb
    _ = (a.hom ≫ pullback.snd c g) ≫ g := by
      have hsym : (pullbackSymmetry c g).hom ≫ pullback.fst g c =
          pullback.snd c g := pullbackSymmetry_hom_comp_fst c g
      exact (congrArg (fun f => a.hom ≫ f)
        (Category.assoc (pullbackSymmetry c g).hom (pullback.fst g c) g).symm).trans
        ((congrArg (fun f => a.hom ≫ (f ≫ g)) hsym).trans
          (Category.assoc _ _ _).symm)
    _ = Spec.map (CommRingCat.ofHom (InfinityChart.originalFourierLaurentCubicSourceQuotientRingHom n s)) :=
      (congrArg (fun f => f ≫ g)
        (originalLocalFourierLaurentCubicBaseChangeIso_projection n s)).trans
          (originalFourierLaurentCubicSourceQuotientSpec_eq n s).symm

theorem originalLocalFourierProductProperCommonOpenIso_projection
    (n : ℕ) (s : Kˣ) :
    (originalLocalFourierProductProperCommonOpenIso n s).hom ≫
      Spec.map (CommRingCat.ofHom (InfinityChart.originalFourierProperOverlapQuotientRingHom n s)) =
    (originalLocalFourierProductCover n s).hom := by
  let a := originalLocalFourierProductLaurentCubicIso n s
  let b := InfinityChart.originalFourierLaurentCubicOpenIso n (s : K)
  let q := Spec.map (CommRingCat.ofHom (InfinityChart.originalFourierLaurentCubicSourceQuotientRingHom n s))
  let r := Spec.map (CommRingCat.ofHom (InfinityChart.originalFourierProperOverlapQuotientRingHom n s))
  have hb : b.hom ≫ r = q := by
    have h := originalFourierProperOverlapQuotientSpec_projection n s
    calc
      _ = b.hom ≫ (b.inv ≫ q) := congrArg (fun f => b.hom ≫ f) h.symm
      _ = _ := Iso.hom_inv_id_assoc b q
  have ha : a.inv ≫ q = (originalLocalFourierProductCover n s).hom := by
    calc
      _ = a.inv ≫ (a.hom ≫ (originalLocalFourierProductCover n s).hom) :=
        congrArg (fun f => a.inv ≫ f)
          (originalLocalFourierProductLaurentCubicIso_projection n s).symm
      _ = _ := Iso.inv_hom_id_assoc a _
  change (a.inv ≫ b.hom) ≫ r = _
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun f => a.inv ≫ f) hb).trans ha)

variable (ℓ : ℕ) [Fact ℓ.Prime]

def originalLocalFourierNativeProperOverlapCoefficientIso (n : ℕ) (s : Kˣ) :=
  let e := originalLocalFourierProductProperCommonOpenIso n s
  coefficientUnitCompositeForwardIso (primeCoefficientField 3 ℓ) e.symm
    (originalLocalFourierProductCover n s).hom
    (Spec.map (CommRingCat.ofHom (InfinityChart.originalFourierProperOverlapQuotientRingHom n s))) (by
      calc
        e.inv ≫ (originalLocalFourierProductCover n s).hom =
            e.inv ≫ (e.hom ≫ Spec.map (CommRingCat.ofHom (InfinityChart.originalFourierProperOverlapQuotientRingHom n s))) :=
          congrArg (fun f => e.inv ≫ f)
            (originalLocalFourierProductProperCommonOpenIso_projection n s).symm
        _ = _ := Iso.inv_hom_id_assoc e _)

end Ree
