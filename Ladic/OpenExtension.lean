/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.CategoryTheory.Subterminal
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

@[expose] public section

/-! # Exact extension by zero for a subterminal object

The presheaf agrees with the given slice presheaf on objects admitting a map
to the subterminal object, and is zero otherwise. Its adjunction to restriction,
preservation of limits and colimits, and restriction-back isomorphism are proved.
Sheafification gives the exact extension-by-zero functor on abelian sheaves.
-/

open CategoryTheory Limits Opposite
open scoped ZeroObject
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
variable {C : Type u} [Category.{v} C] (U : C) (hU : IsSubterminal U)

noncomputable def supportedObject (V : C) (h : Nonempty (V ⟶ U)) : Over U :=
  Over.mk (Classical.choice h)

noncomputable def supportedMap {V W : C} (f : V ⟶ W)
    (hV : Nonempty (V ⟶ U)) (hW : Nonempty (W ⟶ U)) :
    supportedObject U V hV ⟶ supportedObject U W hW :=
  Over.homMk f (hU _ _)

@[simp] theorem supportedMap_id (V : C) (hV : Nonempty (V ⟶ U)) :
    supportedMap U hU (𝟙 V) hV hV = 𝟙 (supportedObject U V hV) := by
  ext
  rfl

@[simp] theorem supportedMap_comp {V W T : C} (f : V ⟶ W) (g : W ⟶ T)
    (hV : Nonempty (V ⟶ U)) (hW : Nonempty (W ⟶ U)) (hT : Nonempty (T ⟶ U)) :
    supportedMap U hU (f ≫ g) hV hT =
      supportedMap U hU f hV hW ≫ supportedMap U hU g hW hT := by
  ext
  rfl

noncomputable def openExtensionObj (F : (Over U)ᵒᵖ ⥤ Ab.{w}) (V : Cᵒᵖ) : Ab.{w} := by
  classical
  exact if h : Nonempty (V.unop ⟶ U) then F.obj (op (supportedObject U V.unop h)) else 0

noncomputable def openExtensionMap (F : (Over U)ᵒᵖ ⥤ Ab.{w}) {V W : Cᵒᵖ} (f : V ⟶ W) :
    openExtensionObj U F V ⟶ openExtensionObj U F W := by
  classical
  by_cases hV : Nonempty (V.unop ⟶ U)
  · by_cases hW : Nonempty (W.unop ⟶ U)
    · exact (eqToHom (by simp [openExtensionObj, hV])) ≫
        F.map (supportedMap U hU f.unop hW hV).op ≫
        (eqToHom (by simp [openExtensionObj, hW]))
    · exact 0
  · exact 0

@[simp] theorem openExtensionMap_of_mem (F : (Over U)ᵒᵖ ⥤ Ab.{w})
    {V W : Cᵒᵖ} (f : V ⟶ W) (hV : Nonempty (V.unop ⟶ U))
    (hW : Nonempty (W.unop ⟶ U)) :
    openExtensionMap U hU F f = eqToHom (by simp [openExtensionObj, hV]) ≫
        F.map (supportedMap U hU f.unop hW hV).op ≫
        eqToHom (by simp [openExtensionObj, hW]) := by
  classical
  simp [openExtensionMap, hV, hW]

@[simp] theorem openExtensionMap_of_not_mem (F : (Over U)ᵒᵖ ⥤ Ab.{w})
    {V W : Cᵒᵖ} (f : V ⟶ W) (hV : ¬ Nonempty (V.unop ⟶ U)) :
    openExtensionMap U hU F f = 0 := by
  classical
  simp [openExtensionMap, hV]

noncomputable def openExtensionPresheaf (F : (Over U)ᵒᵖ ⥤ Ab.{w}) : Cᵒᵖ ⥤ Ab.{w} where
  obj := openExtensionObj U F
  map := openExtensionMap U hU F
  map_id V := by
    classical
    by_cases hV : Nonempty (V.unop ⟶ U)
    · simp [openExtensionMap, hV]
    · have hz : IsZero (openExtensionObj U F V) := by
        simpa [openExtensionObj, hV] using isZero_zero Ab.{w}
      exact hz.eq_of_src _ _
  map_comp {V W T} f g := by
    classical
    by_cases hV : Nonempty (V.unop ⟶ U)
    · have hW : Nonempty (W.unop ⟶ U) := ⟨f.unop ≫ Classical.choice hV⟩
      have hT : Nonempty (T.unop ⟶ U) := ⟨g.unop ≫ Classical.choice hW⟩
      simp only [openExtensionMap_of_mem _ _ _ _ hV hT,
        openExtensionMap_of_mem _ _ _ _ hV hW,
        openExtensionMap_of_mem _ _ _ _ hW hT,
        unop_comp, supportedMap_comp U hU g.unop f.unop hT hW hV,
        op_comp, Functor.map_comp]
      simp
    · simp [openExtensionMap_of_not_mem, hV]

noncomputable def openExtensionNatTrans {F G : (Over U)ᵒᵖ ⥤ Ab.{w}} (α : F ⟶ G) :
    openExtensionPresheaf U hU F ⟶ openExtensionPresheaf U hU G where
  app V := by
    classical
    by_cases hV : Nonempty (V.unop ⟶ U)
    · exact eqToHom (by simp [openExtensionPresheaf, openExtensionObj, hV]) ≫
        α.app (op (supportedObject U V.unop hV)) ≫
        eqToHom (by simp [openExtensionPresheaf, openExtensionObj, hV])
    · exact 0
  naturality {V W} f := by
    classical
    by_cases hV : Nonempty (V.unop ⟶ U)
    · have hW : Nonempty (W.unop ⟶ U) := ⟨f.unop ≫ Classical.choice hV⟩
      simp only [dif_pos hV, dif_pos hW, openExtensionPresheaf,
        openExtensionMap_of_mem _ _ _ _ hV hW]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [α.naturality_assoc]
    · have hz : IsZero (openExtensionPresheaf U hU F |>.obj V) := by
        simpa [openExtensionPresheaf, openExtensionObj, hV] using isZero_zero Ab.{w}
      exact hz.eq_of_src _ _

noncomputable def openExtensionPresheafFunctor :
    ((Over U)ᵒᵖ ⥤ Ab.{w}) ⥤ (Cᵒᵖ ⥤ Ab.{w}) where
  obj := openExtensionPresheaf U hU
  map := openExtensionNatTrans U hU
  map_id F := by
    classical
    apply NatTrans.ext
    funext V
    by_cases hV : Nonempty (V.unop ⟶ U)
    · simp [openExtensionNatTrans, hV]
    · have hz : IsZero ((openExtensionPresheaf U hU F).obj V) := by
        simpa [openExtensionPresheaf, openExtensionObj, hV] using isZero_zero Ab.{w}
      exact hz.eq_of_src _ _
  map_comp {F G H} α β := by
    classical
    apply NatTrans.ext
    funext V
    by_cases hV : Nonempty (V.unop ⟶ U)
    · simp [openExtensionNatTrans, hV]
    · simp [openExtensionNatTrans, hV]

noncomputable def openExtensionEvaluationIso (V : Cᵒᵖ) (hV : Nonempty (V.unop ⟶ U)) :
    openExtensionPresheafFunctor U hU ⋙ (evaluation Cᵒᵖ Ab.{w}).obj V ≅
      (evaluation (Over U)ᵒᵖ Ab.{w}).obj (op (supportedObject U V.unop hV)) := by
  classical
  refine NatIso.ofComponents (fun F => eqToIso (by simp [openExtensionPresheafFunctor,
    openExtensionPresheaf, openExtensionObj, hV])) ?_
  intro F G α
  simp [openExtensionPresheafFunctor, openExtensionNatTrans, hV]

noncomputable def openExtensionEvaluationZeroIso (V : Cᵒᵖ)
    (hV : ¬ Nonempty (V.unop ⟶ U)) :
    openExtensionPresheafFunctor U hU ⋙ (evaluation Cᵒᵖ Ab.{w}).obj V ≅
      (Functor.const ((Over U)ᵒᵖ ⥤ Ab.{w})).obj (0 : Ab.{w}) := by
  classical
  refine NatIso.ofComponents (fun F => eqToIso (by simp [openExtensionPresheafFunctor,
    openExtensionPresheaf, openExtensionObj, hV])) ?_
  intro F G α
  apply (show IsZero ((openExtensionPresheaf U hU F).obj V) from ?_).eq_of_src
  simpa [openExtensionPresheaf, openExtensionObj, hV] using isZero_zero Ab.{w}

instance openExtensionPresheafFunctor_additive : (openExtensionPresheafFunctor U hU).Additive where
  map_add {F G} α β := by
    classical
    apply NatTrans.ext
    funext V
    by_cases hV : Nonempty (V.unop ⟶ U)
    · simp [openExtensionPresheafFunctor, openExtensionNatTrans, hV,
        Preadditive.comp_add, Preadditive.add_comp]
    · simp [openExtensionPresheafFunctor, openExtensionNatTrans, hV]

instance openExtensionPresheafFunctor_preservesLimits :
    PreservesLimitsOfSize.{w,w} (openExtensionPresheafFunctor.{u,v,w} U hU) := by
  apply preservesLimits_of_evaluation
  intro V
  classical
  by_cases hV : Nonempty (V.unop ⟶ U)
  · exact preservesLimits_of_natIso (openExtensionEvaluationIso U hU V hV).symm
  · let Z := (Functor.const ((Over U)ᵒᵖ ⥤ Ab.{w})).obj (0 : Ab.{w})
    have hZ : IsZero Z := Z.isZero (fun _ => isZero_zero _)
    letI := Z.preservesLimitsOfSize_of_isZero hZ
    exact preservesLimits_of_natIso (openExtensionEvaluationZeroIso U hU V hV).symm

instance openExtensionPresheafFunctor_preservesColimits :
    PreservesColimitsOfSize.{w,w} (openExtensionPresheafFunctor.{u,v,w} U hU) := by
  apply preservesColimits_of_evaluation
  intro V
  classical
  by_cases hV : Nonempty (V.unop ⟶ U)
  · exact preservesColimits_of_natIso (openExtensionEvaluationIso U hU V hV).symm
  · let Z := (Functor.const ((Over U)ᵒᵖ ⥤ Ab.{w})).obj (0 : Ab.{w})
    have hZ : IsZero Z := Z.isZero (fun _ => isZero_zero _)
    letI := Z.preservesColimitsOfSize_of_isZero hZ
    exact preservesColimits_of_natIso (openExtensionEvaluationZeroIso U hU V hV).symm

include hU in
@[simp] theorem supportedObject_eq (V : Over U) :
    supportedObject U V.left ⟨V.hom⟩ = V := by
  exact CostructuredArrow.obj_ext (supportedObject U V.left ⟨V.hom⟩) V rfl (hU _ _)

include hU in
theorem openExtensionObj_over (F : (Over U)ᵒᵖ ⥤ Ab.{w}) (V : Over U) :
    openExtensionObj U F (op V.left) = F.obj (op V) := by
  classical
  simp [openExtensionObj, show Nonempty (V.left ⟶ U) from ⟨V.hom⟩,
    supportedObject_eq U hU V]

noncomputable def openExtensionRestrictionIso (F : (Over U)ᵒᵖ ⥤ Ab.{w}) :
    (Over.forget U).op ⋙ openExtensionPresheaf U hU F ≅ F := by
  classical
  refine NatIso.ofComponents (fun V => eqToIso (by
    change openExtensionObj U F (op V.unop.left) = F.obj V
    simp [openExtensionObj, show Nonempty (V.unop.left ⟶ U) from ⟨V.unop.hom⟩,
      supportedObject_eq U hU V.unop])) ?_
  intro V W f
  change openExtensionMap U hU F f.unop.left.op ≫
    eqToHom (openExtensionObj_over U hU F W.unop) =
      eqToHom (openExtensionObj_over U hU F V.unop) ≫ F.map f
  rw [openExtensionMap_of_mem U hU F f.unop.left.op
    (show Nonempty (V.unop.left ⟶ U) from ⟨V.unop.hom⟩)
    (show Nonempty (W.unop.left ⟶ U) from ⟨W.unop.hom⟩)]
  have he : supportedMap U hU f.unop.left ⟨W.unop.hom⟩ ⟨V.unop.hom⟩ =
      eqToHom (supportedObject_eq U hU W.unop) ≫ f.unop ≫
        eqToHom (supportedObject_eq U hU V.unop).symm := by
    apply Over.OverMorphism.ext
    simp [supportedMap]
  simp only [Quiver.Hom.unop_op]
  rw [he]
  simp only [op_comp, eqToHom_op, Functor.map_comp, eqToHom_map]
  simp

noncomputable def openExtensionDesc {F : (Over U)ᵒᵖ ⥤ Ab.{w}} {H : Cᵒᵖ ⥤ Ab.{w}}
    (β : F ⟶ (Over.forget U).op ⋙ H) : openExtensionPresheaf U hU F ⟶ H where
  app V := by
    classical
    by_cases hV : Nonempty (V.unop ⟶ U)
    · exact eqToHom (by simp [openExtensionPresheaf, openExtensionObj, hV]) ≫
        β.app (op (supportedObject U V.unop hV))
    · exact 0
  naturality {V W} f := by
    classical
    by_cases hV : Nonempty (V.unop ⟶ U)
    · have hW : Nonempty (W.unop ⟶ U) := ⟨f.unop ≫ Classical.choice hV⟩
      simp only [dif_pos hV, dif_pos hW, openExtensionPresheaf,
        openExtensionMap_of_mem _ _ _ _ hV hW, Category.assoc,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      exact congrArg (fun q => eqToHom _ ≫ q)
        (β.naturality (supportedMap U hU f.unop hW hV).op)
    · have hz : IsZero ((openExtensionPresheaf U hU F).obj V) := by
        simpa [openExtensionPresheaf, openExtensionObj, hV] using isZero_zero Ab.{w}
      exact hz.eq_of_src _ _

noncomputable def openExtensionHomEquiv (F : (Over U)ᵒᵖ ⥤ Ab.{w}) (H : Cᵒᵖ ⥤ Ab.{w}) :
    (openExtensionPresheaf U hU F ⟶ H) ≃ (F ⟶ (Over.forget U).op ⋙ H) where
  toFun α := (openExtensionRestrictionIso U hU F).inv ≫ Functor.whiskerLeft (Over.forget U).op α
  invFun := openExtensionDesc U hU
  left_inv α := by
    classical
    apply NatTrans.ext
    funext V
    by_cases hV : Nonempty (V.unop ⟶ U)
    · simp [openExtensionDesc, hV, openExtensionRestrictionIso, supportedObject,
        openExtensionPresheaf, openExtensionObj]
    · have hz : IsZero ((openExtensionPresheaf U hU F).obj V) := by
        simpa [openExtensionPresheaf, openExtensionObj, hV] using isZero_zero Ab.{w}
      exact hz.eq_of_src _ _
  right_inv β := by
    classical
    apply NatTrans.ext
    funext V
    simp [openExtensionDesc, show Nonempty (V.unop.left ⟶ U) from ⟨V.unop.hom⟩,
      openExtensionRestrictionIso]
    rw [β.congr (congrArg op (supportedObject_eq U hU V.unop))]
    simp [eqToHom_map]
    change β.app V ≫ H.map (𝟙 ((Over.forget U).op.obj V)) = β.app V
    rw [H.map_id]
    exact Category.comp_id (β.app V)

noncomputable def openExtensionPresheafAdjunction :
    openExtensionPresheafFunctor.{u,v,w} U hU ⊣
      (Functor.whiskeringLeft (Over U)ᵒᵖ Cᵒᵖ Ab.{w}).obj (Over.forget U).op :=
  Adjunction.mkOfHomEquiv {
    homEquiv := openExtensionHomEquiv U hU
    homEquiv_naturality_left_symm := by
      intro F G H α β
      classical
      apply NatTrans.ext
      funext V
      by_cases hV : Nonempty (V.unop ⟶ U)
      · simp [openExtensionHomEquiv, openExtensionDesc, openExtensionPresheafFunctor,
          openExtensionNatTrans, hV]
      · simp [openExtensionHomEquiv, openExtensionDesc, openExtensionPresheafFunctor,
          openExtensionNatTrans, hV]
    homEquiv_naturality_right := by
      intro F H K α β
      simp [openExtensionHomEquiv, Category.assoc] }

variable (J : GrothendieckTopology C) [HasSheafify J Ab.{w}]
  [HasSheafify (J.over U) Ab.{w}]

noncomputable def openExtensionSheafFunctor : Sheaf (J.over U) Ab.{w} ⥤ Sheaf J Ab.{w} :=
  sheafToPresheaf (J.over U) Ab.{w} ⋙ openExtensionPresheafFunctor U hU ⋙
    presheafToSheaf J Ab.{w}

noncomputable def openExtensionSheafAdjunction :
    openExtensionSheafFunctor U hU J ⊣ J.overPullback Ab.{w} U :=
  ((openExtensionPresheafAdjunction U hU).comp (sheafificationAdjunction J Ab.{w})).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf (J.over U) Ab.{w}) (Functor.FullyFaithful.id _)
      (Iso.refl _) (Iso.refl _)

instance openExtensionSheafFunctor_isLeftAdjoint :
    (openExtensionSheafFunctor.{u,v,w} U hU J).IsLeftAdjoint :=
  (openExtensionSheafAdjunction U hU J).isLeftAdjoint

instance openExtensionSheafFunctor_additive :
    (openExtensionSheafFunctor.{u,v,w} U hU J).Additive := by
  unfold openExtensionSheafFunctor
  infer_instance

instance openExtensionSheafFunctor_preservesFiniteLimits :
    PreservesFiniteLimits (openExtensionSheafFunctor.{u,v,w} U hU J) := by
  haveI : PreservesFiniteLimits (openExtensionPresheafFunctor.{u,v,w} U hU) :=
    PreservesLimitsOfSize.preservesFiniteLimits _
  haveI : PreservesFiniteLimits
      (openExtensionPresheafFunctor.{u,v,w} U hU ⋙ presheafToSheaf J Ab.{w}) :=
    comp_preservesFiniteLimits _ _
  exact comp_preservesFiniteLimits _ _

instance openExtensionSheafFunctor_preservesHomology :
    (openExtensionSheafFunctor.{u,v,w} U hU J).PreservesHomology := by infer_instance

section Restriction
variable [∀ (F : (Over U)ᵒᵖ ⥤ Ab.{w}),
  (Over.forget U).op.HasPointwiseRightKanExtension F]

noncomputable def openExtensionSheafRestrictionIso (F : Sheaf (J.over U) Ab.{w}) :
    (J.overPullback Ab.{w} U).obj ((openExtensionSheafFunctor U hU J).obj F) ≅ F :=
  ((Over.forget U).pushforwardContinuousSheafificationCompatibility Ab.{w} (J.over U) J).symm.app
      (openExtensionPresheaf U hU F.obj) ≪≫
    (presheafToSheaf (J.over U) Ab.{w}).mapIso (openExtensionRestrictionIso U hU F.obj) ≪≫
    asIso ((sheafificationAdjunction (J.over U) Ab.{w}).counit.app F)

end Restriction
end Ladic

