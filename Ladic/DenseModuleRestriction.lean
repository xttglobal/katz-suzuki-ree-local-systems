/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
universe v r
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

section
variable {C D : Type*} [Category* C] [Category* D]
    (G : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [G.IsContinuous J K] (R : Sheaf K RingCat.{r})

/-- Restrict module sheaves to a site and restrict their ring of scalars
along the same functor. -/
noncomputable def siteModuleRestriction : SheafOfModules.{v} R ⥤
    SheafOfModules.{v} ((G.sheafPushforwardContinuous RingCat.{r} J K).obj R) :=
  SheafOfModules.pushforward (F := G) (𝟙 _)

variable [G.IsCoverDense K] [K.HasSheafCompose (forget Ab.{v})]

/-- Linearity of a morphism of abelian sheaves can be checked on a covering
dense collection of objects. -/
theorem moduleHom_linear_of_coverDense {M N : SheafOfModules.{v} R}
    (α : (SheafOfModules.toSheaf R).obj M ⟶ (SheafOfModules.toSheaf R).obj N)
    (hα : ∀ (V : Cᵒᵖ) (r : R.obj.obj (G.op.obj V)) (m : M.val.obj (G.op.obj V)),
      α.hom.app (G.op.obj V) (r • m) =
        @SMul.smul (R.obj.obj (G.op.obj V)) (N.val.obj (G.op.obj V)) inferInstance r
          (α.hom.app (G.op.obj V) m))
    (U : Dᵒᵖ) (r : R.obj.obj U) (m : M.val.obj U) :
    α.hom.app U (r • m) =
      @SMul.smul (R.obj.obj U) (N.val.obj U) inferInstance r (α.hom.app U m) := by
  apply Functor.IsCoverDense.ext G
    ((sheafCompose K (forget Ab.{v})).obj ((SheafOfModules.toSheaf R).obj N)) U.unop
  intro V f
  change N.val.map f.op (α.hom.app U (r • m)) =
    N.val.map f.op (@SMul.smul (R.obj.obj U) (N.val.obj U) inferInstance r (α.hom.app U m))
  have hn (x : M.val.obj U) :
      α.hom.app (op (G.obj V)) (M.val.map f.op x) =
        N.val.map f.op (α.hom.app U x) :=
    congrArg (fun z => z x) (α.hom.naturality f.op)
  calc
    N.val.map f.op (α.hom.app U (r • m)) =
        α.hom.app (op (G.obj V)) (M.val.map f.op (r • m)) := (hn (r • m)).symm
    _ = α.hom.app (op (G.obj V)) (R.obj.map f.op r • M.val.map f.op m) :=
      congrArg (fun x => α.hom.app (op (G.obj V)) x) (M.val.map_smul f.op r m)
    _ = @SMul.smul (R.obj.obj (op (G.obj V))) (N.val.obj (op (G.obj V))) inferInstance
        (R.obj.map f.op r) (α.hom.app (op (G.obj V)) (M.val.map f.op m)) :=
      hα (op V) _ _
    _ = @SMul.smul (R.obj.obj (op (G.obj V))) (N.val.obj (op (G.obj V))) inferInstance
        (R.obj.map f.op r) (N.val.map f.op (α.hom.app U m)) :=
      congrArg (fun x : N.val.obj (op (G.obj V)) => R.obj.map f.op r • x) (hn m)
    _ = N.val.map f.op (@SMul.smul (R.obj.obj U) (N.val.obj U) inferInstance r (α.hom.app U m)) :=
      (N.val.map_smul f.op r (α.hom.app U m)).symm

variable [(G.sheafPushforwardContinuous Ab.{v} J K).Full]

/-- Module-linear morphisms extend uniquely from a dense subsite: extend
the underlying abelian-sheaf morphism, then descend its linearity. -/
noncomputable instance siteModuleRestriction_full : (siteModuleRestriction.{v} G J K R).Full where
  map_surjective {M N} f := by
    let S := (G.sheafPushforwardContinuous RingCat.{r} J K).obj R
    let T := G.sheafPushforwardContinuous Ab.{v} J K
    let q : T.obj ((SheafOfModules.toSheaf R).obj M) ⟶
        T.obj ((SheafOfModules.toSheaf R).obj N) := (SheafOfModules.toSheaf S).map f
    obtain ⟨α, hα⟩ := T.map_surjective q
    have ha (V : Cᵒᵖ) (m : M.val.obj (G.op.obj V)) :
        α.hom.app (G.op.obj V) m = f.val.app V m :=
      congrArg (fun z => z.hom.app V m) hα
    have hl (U : Dᵒᵖ) (r : R.obj.obj U) (m : M.val.obj U) :
        α.hom.app U (r • m) =
          @SMul.smul (R.obj.obj U) (N.val.obj U) inferInstance r (α.hom.app U m) := by
      apply moduleHom_linear_of_coverDense G K R α
      intro V a n
      rw [ha, ha]
      exact (f.val.app V).hom.map_smul a n
    let β : M ⟶ N := ⟨{
      app := fun U => ModuleCat.ofHom {
        toAddHom := (α.hom.app U).hom.toAddHom
        map_smul' := hl U }
      naturality := fun {U V} f => by
        ext x
        exact congrArg (fun z => z x) (α.hom.naturality f) }⟩
    refine ⟨β, ?_⟩
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro V
    ext m
    exact ha V m

end

section
variable {C D : Type*} [Category* C] [Category* D]
    (G : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [G.IsContinuous J K] (R : Sheaf K RingCat.{r})
    [(G.sheafPushforwardContinuous Ab.{v} J K).Faithful]

instance siteModuleRestriction_faithful : (siteModuleRestriction.{v} G J K R).Faithful where
  map_injective {M N} f g h := by
    apply (SheafOfModules.toSheaf R).map_injective
    apply (G.sheafPushforwardContinuous Ab.{v} J K).map_injective
    exact congrArg (fun z => (SheafOfModules.toSheaf
      ((G.sheafPushforwardContinuous RingCat.{r} J K).obj R)).map z) h

end
end Ladic
