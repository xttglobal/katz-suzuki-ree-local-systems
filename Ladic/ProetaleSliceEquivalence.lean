/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IntegralSheaf
public import Mathlib.CategoryTheory.Sites.Over

@[expose] public section

/-! The slice of the small pro-étale site over a weakly étale object. -/
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
variable {X : Scheme.{u}} (U : X.ProEt)

instance proetale_morphism_weaklyEtale {V W : X.ProEt} (f : V ⟶ W) :
    WeaklyEtale f.left := by
  haveI : WeaklyEtale (f.left ≫ W.hom) := by
    rw [MorphismProperty.Over.w]
    infer_instance
  exact WeaklyEtale.of_comp f.left W.hom

/-- Forget the original base of an object over `U` in the small pro-étale site. -/
def proetaleSliceFunctor : Over U ⥤ U.left.ProEt where
  obj V := ProEt.mk V.hom.left
  map f := MorphismProperty.Over.homMk f.left.left
    (congrArg (fun g => g.left) f.w)
  map_id _ := by apply MorphismProperty.Over.Hom.ext; rfl
  map_comp _ _ := by apply MorphismProperty.Over.Hom.ext; rfl

/-- Regard a scheme weakly étale over `U` as an object of the slice over `U`. -/
def proetaleSliceInverse : U.left.ProEt ⥤ Over U where
  obj V := Over.mk (MorphismProperty.Over.homMk V.hom (A := ProEt.mk (V.hom ≫ U.hom)))
  map {V W} f := Over.homMk (MorphismProperty.Over.homMk f.left (by
    change f.left ≫ (W.hom ≫ U.hom) = V.hom ≫ U.hom
    simpa only [Category.assoc] using congrArg (fun g => g ≫ U.hom)
      (MorphismProperty.Over.w f))) (by
        apply MorphismProperty.Over.Hom.ext
        exact MorphismProperty.Over.w f)
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- Equivalence with the small pro-étale category of the covering scheme. -/
def proetaleSliceEquivalence : Over U ≌ U.left.ProEt where
  functor := proetaleSliceFunctor U
  inverse := proetaleSliceInverse U
  unitIso := NatIso.ofComponents (fun V => Over.isoMk
    (MorphismProperty.Over.isoMk (Iso.refl _) (by
      change 𝟙 _ ≫ (V.hom.left ≫ U.hom) = V.left.hom
      simpa only [Category.id_comp] using MorphismProperty.Over.w V.hom))) (by
        intro V W f
        apply Over.OverMorphism.ext
        apply MorphismProperty.Over.Hom.ext
        change f.left.left ≫ 𝟙 _ = 𝟙 _ ≫ f.left.left
        simp)
  counitIso := NatIso.ofComponents (fun V => MorphismProperty.Over.isoMk (Iso.refl _)) (by
    intro V W f
    apply MorphismProperty.Over.Hom.ext
    change f.left ≫ 𝟙 _ = 𝟙 _ ≫ f.left
    simp)
  functor_unitIso_comp V := by
    apply MorphismProperty.Over.Hom.ext
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 V.left.left
    simp

instance : (proetaleSliceFunctor U).IsEquivalence :=
  inferInstanceAs (proetaleSliceEquivalence U).functor.IsEquivalence

instance : (proetaleSliceInverse U).IsEquivalence :=
  inferInstanceAs (proetaleSliceEquivalence U).inverse.IsEquivalence

lemma proetaleSliceFunctor_precoverage :
    (ProEt.precoverage U.left).comap (proetaleSliceFunctor U) =
      (ProEt.precoverage X).comap (Over.forget U) := by
  rw [ProEt.precoverage, ProEt.precoverage, ← Precoverage.comap_comp,
    ← Precoverage.comap_comp]
  rfl

lemma proetaleSliceInverse_precoverage :
    ((ProEt.precoverage X).comap (Over.forget U)).comap (proetaleSliceInverse U) =
      ProEt.precoverage U.left := by
  rw [ProEt.precoverage, ProEt.precoverage, ← Precoverage.comap_comp,
    ← Precoverage.comap_comp]
  rfl

instance proetalePrecoverage_stable (Y : Scheme.{u}) :
    (ProEt.precoverage Y).IsStableUnderBaseChange := by
  unfold ProEt.precoverage
  infer_instance

instance proetaleSliceFunctor_continuous :
    (proetaleSliceFunctor U).IsContinuous ((ProEt.topology X).over U)
      (ProEt.topology U.left) := by
  rw [ProEt.topology, over_toGrothendieck_eq_toGrothendieck_comap_forget]
  apply CategoryTheory.Functor.isContinuous_toGrothendieck_of_pullbacksPreservedBy
  rw [proetaleSliceFunctor_precoverage]

instance proetaleSliceInverse_continuous :
    (proetaleSliceInverse U).IsContinuous (ProEt.topology U.left)
      ((ProEt.topology X).over U) := by
  rw [ProEt.topology, over_toGrothendieck_eq_toGrothendieck_comap_forget]
  apply CategoryTheory.Functor.isContinuous_toGrothendieck_of_pullbacksPreservedBy
  rw [proetaleSliceInverse_precoverage]

instance proetaleSliceInverse_dense :
    (proetaleSliceInverse U).IsDenseSubsite (ProEt.topology U.left)
      ((ProEt.topology X).over U) where
  functorPushforward_mem_iff {V S} := by
    constructor
    · intro h
      have h' := (CoverPreserving.of_isContinuous (proetaleSliceFunctor U)
        ((ProEt.topology X).over U) (ProEt.topology U.left)).cover_preserve h
      have h'' := (ProEt.topology U.left).pullback_stable
        ((proetaleSliceEquivalence U).symm.unit.app V) h'
      change Sieve.pullback ((proetaleSliceEquivalence U).symm.unit.app V)
        (Sieve.functorPushforward (proetaleSliceEquivalence U).symm.inverse
          (Sieve.functorPushforward (proetaleSliceEquivalence U).symm.functor S)) ∈
            (ProEt.topology U.left) V at h''
      simpa only [Sieve.pullback_functorPushforward_equivalence_eq] using h''
    · exact (CoverPreserving.of_isContinuous (proetaleSliceInverse U)
        (ProEt.topology U.left) ((ProEt.topology X).over U)).cover_preserve

/-- Sheaves on the slice site are sheaves on the covering scheme. -/
def proetaleSliceSheafEquivalence (A : Type*) [Category* A] :
    Sheaf ((ProEt.topology X).over U) A ≌ Sheaf (ProEt.topology U.left) A :=
  letI : (proetaleSliceEquivalence U).inverse.IsDenseSubsite
      (ProEt.topology U.left) ((ProEt.topology X).over U) := proetaleSliceInverse_dense U
  (proetaleSliceEquivalence U).sheafCongr _ _ A

/-- Restricting continuous coefficients to the slice gives the covering scheme's coefficients. -/
noncomputable def proetaleSliceCoefficientIso (K : Type v) [CommRing K]
    [TopologicalSpace K] [IsTopologicalRing K] :
    (proetaleSliceSheafEquivalence U RingCat.{max u v}).functor.obj
      ((coefficientRing X K).over U) ≅ coefficientRing U.left K := Iso.refl _

/-- Equivalence for modules over the continuous coefficient rings. -/
noncomputable def proetaleSliceModuleEquivalence (K : Type v) [CommRing K]
    [TopologicalSpace K] [IsTopologicalRing K] :
    SheafOfModules.{w} ((coefficientRing X K).over U) ≌
      SheafOfModules.{w} (coefficientRing U.left K) := by
  let e := proetaleSliceEquivalence U
  letI : e.functor.IsContinuous ((ProEt.topology X).over U) (ProEt.topology U.left) :=
    proetaleSliceFunctor_continuous U
  letI : e.inverse.IsContinuous (ProEt.topology U.left) ((ProEt.topology X).over U) :=
    proetaleSliceInverse_continuous U
  exact (SheafOfModules.pushforwardPushforwardEquivalence e
    (S := (coefficientRing X K).over U) (R := coefficientRing U.left K)
    (𝟙 _) (𝟙 _) (by ext V : 2; rfl) (by ext V : 2; rfl)).symm

end Ladic
