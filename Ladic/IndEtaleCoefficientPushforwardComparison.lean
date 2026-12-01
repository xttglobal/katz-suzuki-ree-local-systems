/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IndEtaleCoefficientModuleEquivalence
public import Ladic.IndEtaleCoefficientBaseChangeMap

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The geometric direct image of coefficient modules agrees with affine
direct image through the tensor-product spectrum comparison. -/
noncomputable def indEtaleCoefficientPushforwardComparison (R : Type u) [CommRing R]
    (I : Ideal R) (K : Type (u + 1))
    [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [T1Space K] :
    SheafOfModules.pushforward
        (coefficientBaseChange (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) K) ⋙
      indEtaleCoefficientModuleRestriction R K ≅
    indEtaleCoefficientModuleRestriction (R ⧸ I) K ⋙
      SheafOfModules.pushforward (indEtaleClosedCoefficientBaseChange R I K) := by
  let S := R ⧸ I
  let g := proetaleBaseChange (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
  let b := (indEtaleBaseChangeFunctor R S).op
  let JR := indEtaleAlgebraTopology R
  let JS := indEtaleAlgebraTopology S
  let KR := ProEt.topology (Spec (.of R))
  let KS := ProEt.topology (Spec (.of S))
  haveI : (indEtaleAlgebraSpec R).IsContinuous JR KR := by
    unfold JR indEtaleAlgebraTopology
    infer_instance
  haveI : (indEtaleAlgebraSpec S).IsContinuous JS KS := by
    unfold JS indEtaleAlgebraTopology
    infer_instance
  haveI := Functor.isContinuous_comp (indEtaleAlgebraSpec R) g JR KR KS
  haveI := Functor.isContinuous_comp b (indEtaleAlgebraSpec S) JR JS KS
  let φ := coefficientBaseChange (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) K
  let ψ := indEtaleClosedCoefficientBaseChange R I K
  let φ' : indEtaleCoefficientRing R K ⟶
      ((indEtaleAlgebraSpec R ⋙ g).sheafPushforwardContinuous RingCat.{u + 1} JR KS).obj
        (coefficientRing (Spec (.of S)) K) :=
    𝟙 (indEtaleCoefficientRing R K) ≫
      ((indEtaleAlgebraSpec R).sheafPushforwardContinuous RingCat.{u + 1} JR KR).map φ
  let ψ' : indEtaleCoefficientRing R K ⟶
      ((b ⋙ indEtaleAlgebraSpec S).sheafPushforwardContinuous RingCat.{u + 1} JR KS).obj
        (coefficientRing (Spec (.of S)) K) :=
    ψ ≫ (b.sheafPushforwardContinuous RingCat.{u + 1} JR JS).map
      (𝟙 (indEtaleCoefficientRing S K))
  have h : φ' ≫ (Functor.sheafPushforwardContinuousNatTrans
      (indEtaleSpecBaseChangeIso R S).hom RingCat.{u + 1} JR KS).app
        (coefficientRing (Spec (.of S)) K) = ψ' := by
    ext A s
    obtain ⟨⟨A⟩⟩ := A
    apply ContinuousMap.ext
    intro p
    let s' : C(PrimeSpectrum A.obj, K) := s
    change s' (((indEtaleSpecBaseChange_isPullback R S A).isoPullback.hom ≫
      pullback.fst ((indEtaleAlgebraSpec R).obj (.op A)).hom
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).base.hom p) =
      (show C(PrimeSpectrum (S ⊗[R] A.obj), K) from
        ((indEtaleClosedCoefficientBaseChange R I K).hom.app (op (.op A))) s') p
    exact (congrArg (fun j : Spec (.of (S ⊗[R] A.obj)) ⟶ Spec (.of A.obj) =>
      s' (j.base.hom p)) (indEtaleSpecBaseChange_isPullback R S A).isoPullback_hom_fst).trans
        (indEtaleClosedCoefficientBaseChange_app_apply R I K A s' p).symm
  exact SheafOfModules.pushforwardComp (F := indEtaleAlgebraSpec R)
      (𝟙 (indEtaleCoefficientRing R K)) φ ≪≫
    SheafOfModules.pushforwardCongr₂ φ' (indEtaleSpecBaseChangeIso R S) h ≪≫
    (SheafOfModules.pushforwardComp (F := b) ψ
      (𝟙 (indEtaleCoefficientRing S K))).symm

end Ladic
