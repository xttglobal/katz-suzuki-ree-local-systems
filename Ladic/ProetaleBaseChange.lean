/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IntegralSheaf
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import Mathlib.CategoryTheory.Sites.InducedTopology

@[expose] public section

/-! Base change on the small pro-étale sites and coefficient rings. -/
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v
set_option backward.isDefEq.respectTransparency false
namespace Ladic
variable {X Y : Scheme.{u}} (f : X ⟶ Y)

noncomputable def proetaleBaseChange : Y.ProEt ⥤ X.ProEt :=
  MorphismProperty.Over.pullback @WeaklyEtale ⊤ f

noncomputable def proetaleBaseChangeForgetIso :
    proetaleBaseChange f ⋙ ProEt.forget X ≅ ProEt.forget Y ⋙ Over.pullback f :=
  MorphismProperty.Over.pullbackCompForgetIso f

noncomputable instance proetaleBaseChange_preservesFiniteLimits :
    PreservesFiniteLimits (proetaleBaseChange f) := by
  haveI : PreservesFiniteLimits (proetaleBaseChange f ⋙ ProEt.forget X) :=
    preservesFiniteLimits_of_natIso (proetaleBaseChangeForgetIso f).symm
  exact preservesFiniteLimits_of_reflects_of_preserves _ (ProEt.forget X)

instance proetaleBaseChange_flat : RepresentablyFlat (proetaleBaseChange f) :=
  flat_of_preservesFiniteLimits _

theorem proetaleBaseChange_coverPreserving :
    CoverPreserving (ProEt.topology Y) (ProEt.topology X) (proetaleBaseChange f) := by
  haveI : (proetaleBaseChange f ⋙ ProEt.forget X).IsContinuous
      (ProEt.topology Y) (proetaleTopology.over X) :=
    Functor.isContinuous_comp' (proetaleBaseChangeForgetIso f).symm
      (ProEt.topology Y) (proetaleTopology.over Y) (proetaleTopology.over X)
  refine ⟨fun {U} S hS => ?_⟩
  rw [show ProEt.topology X = (ProEt.forget X).restrictedTopology (proetaleTopology.over X) from
    MorphismProperty.toGrothendieck_comap_forget_eq_restrictedTopology
      proetalePrecoverage proetalePrecoverage_le_precoverage_weaklyEtale]
  apply Functor.mem_restrictedTopology_of_functorPushforward_mem
  rw [← Sieve.functorPushforward_comp]
  exact (CoverPreserving.of_isContinuous (proetaleBaseChange f ⋙ ProEt.forget X)
    (ProEt.topology Y) (proetaleTopology.over X)).cover_preserve hS

instance proetaleBaseChange_continuous :
    (proetaleBaseChange f).IsContinuous (ProEt.topology Y) (ProEt.topology X) :=
  Functor.isContinuous_iff_coverPreserving.mpr (proetaleBaseChange_coverPreserving f)

/-- Projection from the base-changed scheme to the original covering scheme. -/
noncomputable def proetaleBaseChangeProjection :
    proetaleBaseChange f ⋙ ProEt.forget X ⋙ Over.forget X ⟶
      ProEt.forget Y ⋙ Over.forget Y where
  app U := pullback.fst U.hom f
  naturality U V g := by
    change pullback.lift (pullback.fst U.hom f ≫ g.left)
      (pullback.snd U.hom f) _ ≫ pullback.fst V.hom f = _
    simp

/-- The coefficient-ring map for the geometric morphism, by precomposition
with the fiber-product projection. -/
noncomputable def coefficientBaseChange (K : Type v) [CommRing K]
    [TopologicalSpace K] [IsTopologicalRing K] :
    coefficientRing Y K ⟶
      ((proetaleBaseChange f).sheafPushforwardContinuous RingCat.{max u v}
        (ProEt.topology Y) (ProEt.topology X)).obj (coefficientRing X K) where
  hom := Functor.whiskerRight (NatTrans.op (proetaleBaseChangeProjection f)) (continuousRingPresheaf K)

/-- Direct image on sheaves of modules over the continuous coefficient rings. -/
noncomputable def coefficientPushforward (K : Type v) [CommRing K]
    [TopologicalSpace K] [IsTopologicalRing K] :
    SheafOfModules.{max u v} (coefficientRing X K) ⥤
      SheafOfModules.{max u v} (coefficientRing Y K) :=
  SheafOfModules.pushforward (coefficientBaseChange f K)
end Ladic
