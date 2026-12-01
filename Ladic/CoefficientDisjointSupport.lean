/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientOpenPullback
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

@[expose] public section

/-! # Geometric vanishing for disjoint images

Using empty scheme fiber products, open inverse image kills geometric direct
image from a disjoint scheme. Adjunction gives the dual vanishing of inverse
image of extension by zero. Boundary projection is invertible on such direct
images. These are standard support identities; see the proof of Stacks
61.26.5 and Bhatt--Scholze 6.1.12.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
variable {X Y Z : Scheme.{u}} (K : Type u) [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K]

/-- Coefficient modules have zero sections on an empty site object. -/
theorem coefficientModule_sections_subsingleton (V : X.ProEt) [IsEmpty V.left]
    (M : SheafOfModules.{u + 1} (largeCoefficientRing X K)) :
    Subsingleton (M.val.obj (op V)) := by
  haveI : Subsingleton ((largeCoefficientRing X K).obj.obj (op V)) :=
    inferInstanceAs (Subsingleton C(V.left, ULift.{u + 1} K))
  exact Module.subsingleton ((largeCoefficientRing X K).obj.obj (op V)) _

/-- A fiber product of morphisms with disjoint images is empty. -/
theorem schemePullback_isEmpty_of_disjoint (j : Y ⟶ X) (i : Z ⟶ X)
    (h : Disjoint (Set.range j) (Set.range i)) : IsEmpty (pullback j i : Scheme) := by
  refine ⟨fun x => ?_⟩
  have hx := congrArg (fun f : pullback j i ⟶ X => f x) (pullback.condition (f := j) (g := i))
  exact Set.disjoint_left.mp h ⟨(pullback.fst j i) x, rfl⟩
    ⟨(pullback.snd j i) x, hx.symm⟩

theorem largeCoefficientOpenRestriction_pushforward_isZero
    (j : Y ⟶ X) [IsOpenImmersion j] (i : Z ⟶ X)
    (h : Disjoint (Set.range j) (Set.range i))
    (M : SheafOfModules.{u + 1} (largeCoefficientRing Z K)) :
    IsZero ((largeCoefficientOpenRestriction K j).obj ((largeCoefficientPushforward K i).obj M)) := by
  rw [IsZero.iff_id_eq_zero]
  ext V x
  let W : X.ProEt := ProEt.mk (V.unop.hom ≫ j)
  haveI : IsEmpty ((proetaleBaseChange i).obj W).left := by
    change IsEmpty (pullback (V.unop.hom ≫ j) i : Scheme)
    apply schemePullback_isEmpty_of_disjoint
    apply h.mono_left
    rintro _ ⟨v, rfl⟩
    exact ⟨V.unop.hom v, rfl⟩
  exact (coefficientModule_sections_subsingleton K ((proetaleBaseChange i).obj W) M).elim _ _

/-- Open inverse image kills direct image from a disjoint scheme. -/
theorem largeCoefficientOpenPullback_pushforward_isZero
    (j : Y ⟶ X) [IsOpenImmersion j] (i : Z ⟶ X)
    (h : Disjoint (Set.range j) (Set.range i))
    (M : SheafOfModules.{u + 1} (largeCoefficientRing Z K)) :
    IsZero ((largeCoefficientPullback K j).obj ((largeCoefficientPushforward K i).obj M)) :=
  (largeCoefficientOpenRestriction_pushforward_isZero K j i h M).of_iso
    ((largeCoefficientOpenRestrictionIsoPullback K j).symm.app _)

/-- Inverse image to a disjoint scheme kills extension by zero. -/
theorem largeCoefficientPullback_openExtension_isZero
    (j : Y ⟶ X) [IsOpenImmersion j] (i : Z ⟶ X)
    (h : Disjoint (Set.range j) (Set.range i))
    (M : SheafOfModules.{u + 1} (largeCoefficientRing Y K)) :
    IsZero ((largeCoefficientPullback K i).obj ((largeCoefficientOpenExtension K j).obj M)) := by
  rw [IsZero.iff_id_eq_zero]
  apply ((largeCoefficientPullbackAdjunction K i).homEquiv _ _).injective
  apply ((largeCoefficientOpenExtensionPullbackAdjunction K j).homEquiv _ _).injective
  exact (largeCoefficientOpenPullback_pushforward_isZero K j i h _).eq_of_tgt _ _

/-- The boundary projection is an isomorphism on geometric direct images
from a scheme disjoint from the open. -/
theorem largeCoefficientOpenBoundaryProjection_pushforward_isIso
    (j : Y ⟶ X) [IsOpenImmersion j] (i : Z ⟶ X)
    (h : Disjoint (Set.range j) (Set.range i))
    (M : SheafOfModules.{u + 1} (largeCoefficientRing Z K)) :
    IsIso ((largeCoefficientOpenBoundaryProjection K j).app
      ((largeCoefficientPushforward K i).obj M)) :=
  (largeCoefficientOpenBoundarySequence_shortExact K j _).isIso_g_iff.mpr
    ((largeCoefficientOpenExtension K j).map_isZero
      (largeCoefficientOpenRestriction_pushforward_isZero K j i h M))

noncomputable def largeCoefficientPushforwardBoundaryIso
    (j : Y ⟶ X) [IsOpenImmersion j] (i : Z ⟶ X)
    (h : Disjoint (Set.range j) (Set.range i)) :
    largeCoefficientPushforward K i ≅
      largeCoefficientPushforward K i ⋙ largeCoefficientOpenBoundaryFunctor K j := by
  let τ := Functor.whiskerLeft (largeCoefficientPushforward K i)
    (largeCoefficientOpenBoundaryProjection K j)
  haveI (M : SheafOfModules.{u + 1} (largeCoefficientRing Z K)) : IsIso (τ.app M) :=
    largeCoefficientOpenBoundaryProjection_pushforward_isIso K j i h M
  haveI : IsIso τ := NatIso.isIso_of_isIso_app τ
  exact asIso τ

end Ladic
