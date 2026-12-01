/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.OriginalLocalFourierProductLaurentCubicCover
public import Ree.OriginalLocalFourierQuadraticLaurentReflection

/-! Both deck-coordinate projections of the constructed original
product/Artin--Schreier-cover isomorphism. These identify its quadratic
and cubic factors before asserting any action comparison. -/

@[expose] public noncomputable section
namespace Ree
open Polynomial Ladic CategoryTheory Limits AlgebraicGeometry
open scoped LaurentPolynomial
variable {K : Type} [Field K] [CharP K 3]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem originalLocalFourierCubicPhaseCast_projection
    {R : Type} [CommRing R] (f g : R) (h : f = g) :
    (eqToIso (congrArg (primeASCover 3) h)).hom ≫ primeASCoverMap 3 g =
      primeASCoverMap 3 f := by
  cases h
  exact Category.id_comp _

theorem originalLocalFourierLaurentCubicDeckBaseChange_snd (n : ℕ) (s : Kˣ) :
    (originalLocalFourierLaurentCubicBaseChangeIso n s).hom ≫ pullback.snd _ _ =
      primeASCoverMap 3 (Polynomial.toLaurent (quadraticLocalCubicPhase n (s : K))) := by
  letI : Algebra (LaurentPolynomial K) (LaurentPolynomial K) :=
    (originalLocalFourierQuadraticLaurentMap s).toAlgebra
  let f := Polynomial.toLaurent (descentPhase n (s : K))
  let h := (originalLocalFourierQuadraticLaurentPhase n s).symm
  let e := eqToIso (congrArg (primeASCover 3) h)
  have hc : e.hom ≫ primeASCoverMap 3 (originalLocalFourierQuadraticLaurentMap s f) =
      primeASCoverMap 3 (Polynomial.toLaurent (quadraticLocalCubicPhase n (s : K))) := by
    exact originalLocalFourierCubicPhaseCast_projection _ _ h
  change (e.hom ≫ (primeASCoverBaseChangeIso 3 (B := LaurentPolynomial K) f).hom) ≫
      pullback.snd _ _ = _
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun a => e.hom ≫ a)
      (primeASCoverBaseChangeIso_snd 3 (B := LaurentPolynomial K) f)).trans hc)

theorem originalLocalFourierProductLaurentCubicDeck_fst (n : ℕ) (s : Kˣ) :
    (originalLocalFourierProductLaurentCubicIso n s).hom ≫
      (prod.fst : originalLocalFourierProductCover n s ⟶
        quadraticKummerProetaleObject (laurentConstantUnit s * multiplicativeCoordinate K)).left =
    primeASCoverMap 3 (Polynomial.toLaurent (quadraticLocalCubicPhase n (s : K))) ≫
      (originalLocalFourierQuadraticLaurentCoverIso s).hom := by
  let U := quadraticKummerProetaleObject (laurentConstantUnit s * multiplicativeCoordinate K)
  let V := primeASProetaleObject 3 (Polynomial.toLaurent (descentPhase n (s : K)))
  let p := proetaleProdIsoPullback U V
  let g := originalLocalFourierQuadraticLaurentMorphism s
  let c := V.hom
  let q := U.hom
  let b := originalLocalFourierQuadraticPullbackIso n s
  let a := originalLocalFourierLaurentCubicBaseChangeIso n s
  have hi : p.inv ≫ (prod.fst : U ⨯ V ⟶ U).left = pullback.fst q c :=
    (Iso.inv_comp_eq p).mpr (proetaleProdIsoPullback_hom_fst U V).symm
  have hb : b.hom ≫ pullback.fst q c =
      pullback.fst g c ≫ (originalLocalFourierQuadraticLaurentCoverIso s).hom := by
    dsimp only [b, originalLocalFourierQuadraticPullbackIso, asIso_hom]
    exact pullback.lift_fst _ _ _
  change (a.hom ≫ (pullbackSymmetry _ _).hom ≫ b.hom ≫ p.inv) ≫
      (prod.fst : U ⨯ V ⟶ U).left = _
  calc
    _ = a.hom ≫ (pullbackSymmetry _ _).hom ≫ b.hom ≫ pullback.fst q c := by
      simp only [Category.assoc]
      exact congrArg (fun f => a.hom ≫ (pullbackSymmetry _ _).hom ≫ b.hom ≫ f) hi
    _ = a.hom ≫ (pullbackSymmetry _ _).hom ≫
        (pullback.fst g c ≫ (originalLocalFourierQuadraticLaurentCoverIso s).hom) :=
      congrArg (fun f => a.hom ≫ (pullbackSymmetry _ _).hom ≫ f) hb
    _ = (a.hom ≫ pullback.snd c g) ≫ (originalLocalFourierQuadraticLaurentCoverIso s).hom := by
      have hsym : (pullbackSymmetry c g).hom ≫ pullback.fst g c =
          pullback.snd c g := pullbackSymmetry_hom_comp_fst c g
      exact (congrArg (fun f => a.hom ≫ f)
        (Category.assoc (pullbackSymmetry c g).hom (pullback.fst g c)
          (originalLocalFourierQuadraticLaurentCoverIso s).hom).symm).trans
        ((congrArg (fun f => a.hom ≫ (f ≫
          (originalLocalFourierQuadraticLaurentCoverIso s).hom)) hsym).trans
            (Category.assoc _ _ _).symm)
    _ = _ := congrArg (fun f => f ≫ (originalLocalFourierQuadraticLaurentCoverIso s).hom)
      (originalLocalFourierLaurentCubicDeckBaseChange_snd n s)

theorem originalLocalFourierProductLaurentCubicDeck_snd (n : ℕ) (s : Kˣ) :
    (originalLocalFourierProductLaurentCubicIso n s).hom ≫
      (prod.snd : originalLocalFourierProductCover n s ⟶
        primeASProetaleObject 3 (Polynomial.toLaurent (descentPhase n (s : K)))).left =
    (originalLocalFourierLaurentCubicBaseChangeIso n s).hom ≫ pullback.fst _ _ := by
  let U := quadraticKummerProetaleObject (laurentConstantUnit s * multiplicativeCoordinate K)
  let V := primeASProetaleObject 3 (Polynomial.toLaurent (descentPhase n (s : K)))
  let p := proetaleProdIsoPullback U V
  let g := originalLocalFourierQuadraticLaurentMorphism s
  let c := V.hom
  let q := U.hom
  let b := originalLocalFourierQuadraticPullbackIso n s
  let a := originalLocalFourierLaurentCubicBaseChangeIso n s
  have hi : p.inv ≫ (prod.snd : U ⨯ V ⟶ V).left = pullback.snd q c :=
    (Iso.inv_comp_eq p).mpr (proetaleProdIsoPullback_hom_snd U V).symm
  have hb : b.hom ≫ pullback.snd q c = pullback.snd g c := by
    dsimp only [b, originalLocalFourierQuadraticPullbackIso, asIso_hom]
    exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  change (a.hom ≫ (pullbackSymmetry _ _).hom ≫ b.hom ≫ p.inv) ≫
      (prod.snd : U ⨯ V ⟶ V).left = _
  calc
    _ = a.hom ≫ (pullbackSymmetry _ _).hom ≫ b.hom ≫ pullback.snd q c := by
      simp only [Category.assoc]
      exact congrArg (fun f => a.hom ≫ (pullbackSymmetry _ _).hom ≫ b.hom ≫ f) hi
    _ = a.hom ≫ (pullbackSymmetry _ _).hom ≫ pullback.snd g c :=
      congrArg (fun f => a.hom ≫ (pullbackSymmetry _ _).hom ≫ f) hb
    _ = _ := congrArg (fun f => a.hom ≫ f)
      (show (pullbackSymmetry c g).hom ≫ pullback.snd g c = pullback.fst c g from
        pullbackSymmetry_hom_comp_snd c g)

end Ree
