/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleSliceEquivalence
public import Ladic.ProetaleBaseChange
public import Ladic.ProetaleCover
public import Ladic.CoveringModule

@[expose] public section
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
variable {X : Scheme.{u}} (U : X.ProEt)

/-- The slice product functor is geometric base change to the covering scheme. -/
noncomputable def proetaleSliceStarIso :
    Over.star U ⋙ proetaleSliceFunctor U ≅ proetaleBaseChange U.hom :=
  NatIso.ofComponents (fun V => MorphismProperty.Over.isoMk
    (proetaleProdIsoPullback U V ≪≫ pullbackSymmetry U.hom V.hom) (by
      simp [proetaleSliceFunctor, proetaleBaseChange])) (by
        intro V W f
        apply MorphismProperty.Over.Hom.ext
        apply pullback.hom_ext
        · change (prod.map (𝟙 U) f).left ≫
            ((proetaleProdIsoPullback U W).hom ≫ (pullbackSymmetry U.hom W.hom).hom) ≫
              pullback.fst W.hom U.hom =
            ((proetaleProdIsoPullback U V).hom ≫ (pullbackSymmetry U.hom V.hom).hom) ≫
              pullback.lift (pullback.fst V.hom U.hom ≫ f.left) (pullback.snd V.hom U.hom) _ ≫
                pullback.fst W.hom U.hom
          simp only [Category.assoc, pullbackSymmetry_hom_comp_fst,
            proetaleProdIsoPullback_hom_snd, pullback.lift_fst,
            pullbackSymmetry_hom_comp_fst_assoc,
            proetaleProdIsoPullback_hom_snd_assoc]
          exact congrArg (fun g => g.left) (prod.map_snd (𝟙 U) f)
        · change (prod.map (𝟙 U) f).left ≫
            ((proetaleProdIsoPullback U W).hom ≫ (pullbackSymmetry U.hom W.hom).hom) ≫
              pullback.snd W.hom U.hom =
            ((proetaleProdIsoPullback U V).hom ≫ (pullbackSymmetry U.hom V.hom).hom) ≫
              pullback.lift (pullback.fst V.hom U.hom ≫ f.left) (pullback.snd V.hom U.hom) _ ≫
                pullback.snd W.hom U.hom
          simp only [Category.assoc, pullbackSymmetry_hom_comp_snd,
            proetaleProdIsoPullback_hom_fst, pullback.lift_snd]
          have h := congrArg (fun g => g.left) (prod.map_fst (𝟙 U) f)
          change (prod.map (𝟙 U) f).left ≫ (prod.fst : U ⨯ W ⟶ U).left =
            (prod.fst : U ⨯ V ⟶ U).left ≫ 𝟙 U.left at h
          simpa only [Category.comp_id] using h)

@[reassoc (attr := simp)]
theorem proetaleSliceStarIso_fst (V : X.ProEt) :
    ((proetaleSliceStarIso U).hom.app V).left ≫ pullback.fst V.hom U.hom =
      (prod.snd : U ⨯ V ⟶ V).left := by
  change ((proetaleProdIsoPullback U V).hom ≫ (pullbackSymmetry U.hom V.hom).hom) ≫ _ = _
  simp

/-- Geometric direct image agrees with direct image from the slice after transport. -/
noncomputable def proetaleSliceDirectImageIso (K : Type v) [CommRing K]
    [TopologicalSpace K] [IsTopologicalRing K] :
    (proetaleSliceModuleEquivalence.{u, v, max u v} U K).inverse ⋙
      SheafOfModules.pushforward (SheafOfModules.pushforwardOver
        (R := coefficientRing X K) U) ≅ coefficientPushforward (X := U.left) (Y := X) U.hom K := by
  letI := CategoryTheory.Functor.isContinuous_comp (Over.star U) (proetaleSliceFunctor U)
    (ProEt.topology X) ((ProEt.topology X).over U) (ProEt.topology U.left)
  let φ : (coefficientRing X K).over U ⟶
      ((proetaleSliceFunctor U).sheafPushforwardContinuous RingCat.{max u v}
        ((ProEt.topology X).over U) (ProEt.topology U.left)).obj
          (coefficientRing U.left K) := 𝟙 _
  let δ := SheafOfModules.pushforwardOver (R := coefficientRing X K) U ≫
    ((Over.star U).sheafPushforwardContinuous RingCat.{max u v}
      (ProEt.topology X) ((ProEt.topology X).over U)).map φ
  have h : coefficientBaseChange (X := U.left) (Y := X) U.hom K ≫
      (CategoryTheory.Functor.sheafPushforwardContinuousNatTrans
        (proetaleSliceStarIso U).hom RingCat.{max u v}
          (ProEt.topology X) (ProEt.topology U.left)).app (coefficientRing U.left K) = δ := by
    ext V s
    apply ContinuousMap.ext
    intro x
    let s' : C(V.unop.left, K) := s
    change s' ((pullback.fst V.unop.hom U.hom).base.hom
      (((proetaleSliceStarIso U).hom.app V.unop).left.base.hom x)) =
        s' ((prod.snd : U ⨯ V.unop ⟶ V.unop).left.base.hom x)
    have hh := proetaleSliceStarIso_fst U V.unop
    exact congrArg (fun f : (U ⨯ V.unop).left ⟶ V.unop.left => s' (f.base.hom x)) hh
  exact SheafOfModules.pushforwardComp (F := Over.star U) (G := proetaleSliceFunctor U)
    (SheafOfModules.pushforwardOver (R := coefficientRing X K) U) φ ≪≫
      (SheafOfModules.pushforwardCongr₂ (coefficientBaseChange (X := U.left) (Y := X) U.hom K)
        (proetaleSliceStarIso U) h).symm

/-- The covering module is the geometric direct image of the covering scheme's coefficient line. -/
noncomputable def coveringModuleGeometricIso (K : Type v) [CommRing K]
    [TopologicalSpace K] [IsTopologicalRing K] :
    coveringModule (coefficientRing X K) U ≅
      (coefficientPushforward (X := U.left) (Y := X) U.hom K).obj (SheafOfModules.unit (coefficientRing U.left K)) :=
  (proetaleSliceDirectImageIso U K).app (SheafOfModules.unit (coefficientRing U.left K))

end Ladic
