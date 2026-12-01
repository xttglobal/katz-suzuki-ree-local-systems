/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SliceModuleSumExtension
public import Mathlib.CategoryTheory.Adjunction.Basic

/-! The explicit presheaf direct-sum extension is left adjoint to
restriction to a slice. The two maps are summand inclusion and summand
evaluation, and their inverse laws are proved on the original sections.
The sheaf-level adjunction and injective preservation are separate.
-/

@[expose] public noncomputable section
namespace Ladic
attribute [local instance] Classical.typeDecidableEq
open CategoryTheory Opposite
open scoped DirectSum
universe u v w r
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Type u} [Category.{v} C] (U : C) (R : Cᵒᵖ ⥤ RingCat.{r})

def sliceModuleSumHomRestrict
    {M : PresheafOfModules.{max v w} ((Over.forget U).op ⋙ R)}
    {N : PresheafOfModules.{max v w} R} (α : sliceModuleSumPresheaf U R M ⟶ N) :
    M ⟶ (PresheafOfModules.pushforward₀ (Over.forget U) R).obj N where
  app V := by
    classical
    exact ModuleCat.ofHom ((α.app (op V.unop.left)).hom.comp
      (DirectSum.lof (R.obj (op V.unop.left)) _
        (fun a => M.obj (op (Over.mk a))) V.unop.hom))
  naturality {V W} f := by
    classical
    rcases V with ⟨⟨X, ⟨⟨⟩⟩, a⟩⟩
    rcases W with ⟨⟨Y, ⟨⟨⟩⟩, b⟩⟩
    let V : (Over U)ᵒᵖ := op (Over.mk a)
    let W : (Over U)ᵒᵖ := op (Over.mk b)
    change V ⟶ W at f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change M.obj V at x
    change α.app (op W.unop.left)
        (DirectSum.of (fun b => M.obj (op (Over.mk b))) W.unop.hom
          (M.map f x)) =
      N.map f.unop.left.op
        (α.app (op V.unop.left)
          (DirectSum.of (fun a => M.obj (op (Over.mk a))) V.unop.hom x))
    have h := PresheafOfModules.naturality_apply α f.unop.left.op
      (DirectSum.of (fun a => M.obj (op (Over.mk a))) V.unop.hom x)
    let g : V ⟶ W := (Over.homMk f.unop.left (Over.w f.unop)).op
    have hg : g = f := by
      apply Quiver.Hom.unop_inj
      ext
      rfl
    have hx : M.map g x = M.map f x :=
      congrArg (fun k : V ⟶ W => M.map k x) hg
    have hgen := congrArg
      (DirectSum.of (fun c : W.unop.left ⟶ U => M.obj (op (Over.mk c))) W.unop.hom) hx
    have hα := congrArg (fun z => α.app (op W.unop.left) z) hgen
    have ht := congrArg (fun z => α.app (op W.unop.left) z)
      (sliceModuleSumGenerator_transport U R M f.unop.left
        V.unop.hom W.unop.hom (Over.w f.unop) x)
    have hm := congrArg (fun z => α.app (op W.unop.left) z)
      (sliceModuleSumMap_of U R M f.unop.left.op V.unop.hom x)
    exact hα.symm.trans (ht.symm.trans (hm.symm.trans h))

theorem sliceModuleSumHomRestrict_app
    {M : PresheafOfModules.{max v w} ((Over.forget U).op ⋙ R)}
    {N : PresheafOfModules.{max v w} R}
    (α : sliceModuleSumPresheaf U R M ⟶ N) (V : (Over U)ᵒᵖ)
    (x : M.obj V) :
    (sliceModuleSumHomRestrict U R α).app V x =
      α.app (op V.unop.left)
        (DirectSum.of (fun a => M.obj (op (Over.mk a))) V.unop.hom x) := rfl

def sliceModuleSumHomDesc
    {M : PresheafOfModules.{max v w} ((Over.forget U).op ⋙ R)}
    {N : PresheafOfModules.{max v w} R}
    (β : M ⟶ (PresheafOfModules.pushforward₀ (Over.forget U) R).obj N) :
    sliceModuleSumPresheaf U R M ⟶ N where
  app V := by
    classical
    exact ModuleCat.ofHom (DirectSum.toModule (R.obj V) _ (N.obj V)
      (fun a : V.unop ⟶ U => (β.app (op (Over.mk a))).hom))
  naturality {V W} f := by
    classical
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    induction x using DirectSum.induction_on with
    | zero => simp only [map_zero]
    | of a x =>
      change DirectSum.toModule (R.obj W) _ (N.obj W)
          (fun b : W.unop ⟶ U => (β.app (op (Over.mk b))).hom)
          (sliceModuleSumMap U R M f (DirectSum.of _ a x)) =
        N.map f (DirectSum.toModule (R.obj V) _ (N.obj V)
          (fun b : V.unop ⟶ U => (β.app (op (Over.mk b))).hom)
            (DirectSum.of _ a x))
      rw [sliceModuleSumMap_of]
      change DirectSum.toAddMonoid
          (fun b : W.unop ⟶ U => (β.app (op (Over.mk b))).hom.toAddMonoidHom)
          (DirectSum.of (fun b => M.obj (op (Over.mk b))) (f.unop ≫ a)
            (M.map (show Over.mk (f.unop ≫ a) ⟶ Over.mk a from
              Over.homMk f.unop rfl).op x)) =
        N.map f (DirectSum.toAddMonoid
          (fun b : V.unop ⟶ U => (β.app (op (Over.mk b))).hom.toAddMonoidHom)
          (DirectSum.of (fun b => M.obj (op (Over.mk b))) a x))
      rw [DirectSum.toAddMonoid_of, DirectSum.toAddMonoid_of]
      exact PresheafOfModules.naturality_apply β
        (show Over.mk (f.unop ≫ a) ⟶ Over.mk a from Over.homMk f.unop rfl).op x
    | add x y hx hy => simp only [map_add, hx, hy]

theorem sliceModuleSumHomDesc_of
    {M : PresheafOfModules.{max v w} ((Over.forget U).op ⋙ R)}
    {N : PresheafOfModules.{max v w} R}
    (β : M ⟶ (PresheafOfModules.pushforward₀ (Over.forget U) R).obj N)
    (V : Cᵒᵖ) (a : V.unop ⟶ U) (x : M.obj (op (Over.mk a))) :
    (sliceModuleSumHomDesc U R β).app V
        (DirectSum.of (fun b => M.obj (op (Over.mk b))) a x) =
      β.app (op (Over.mk a)) x := by
  classical
  let τ : ∀ b : V.unop ⟶ U, M.obj (op (Over.mk b)) →+ N.obj V :=
    fun b => (β.app (op (Over.mk b))).hom.toAddMonoidHom
  change DirectSum.toAddMonoid τ
      (DirectSum.of (fun b => M.obj (op (Over.mk b))) a x) = _
  exact DirectSum.toAddMonoid_of τ a x

def sliceModuleSumHomEquiv
    (M : PresheafOfModules.{max v w} ((Over.forget U).op ⋙ R))
    (N : PresheafOfModules.{max v w} R) :
    (sliceModuleSumPresheaf U R M ⟶ N) ≃
      (M ⟶ (PresheafOfModules.pushforward₀ (Over.forget U) R).obj N) where
  toFun := sliceModuleSumHomRestrict U R
  invFun := sliceModuleSumHomDesc U R
  left_inv α := by
    classical
    apply PresheafOfModules.hom_ext
    intro V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    induction x using DirectSum.induction_on with
    | zero => simp only [map_zero]
    | of a x =>
      rw [sliceModuleSumHomDesc_of, sliceModuleSumHomRestrict_app]
      rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  right_inv β := by
    classical
    apply PresheafOfModules.hom_ext
    intro V
    rcases V with ⟨⟨X, ⟨⟨⟩⟩, a⟩⟩
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rw [sliceModuleSumHomRestrict_app, sliceModuleSumHomDesc_of]
    rfl

def sliceModuleSumPresheafAdjunction :
    sliceModuleSumFunctor U R ⊣ PresheafOfModules.pushforward₀ (Over.forget U) R :=
  Adjunction.mkOfHomEquiv {
    homEquiv := sliceModuleSumHomEquiv U R
    homEquiv_naturality_left_symm := by
      intro M M' N α β
      classical
      apply PresheafOfModules.hom_ext
      intro V
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      induction x using DirectSum.induction_on with
      | zero => simp only [map_zero]
      | of a x =>
        change (sliceModuleSumHomDesc U R (α ≫ β)).app V
            (DirectSum.of (fun a => M.obj (op (Over.mk a))) a x) =
          (sliceModuleSumHomDesc U R β).app V
            (sliceModuleSumHomApp U R α V
              (DirectSum.of (fun a => M.obj (op (Over.mk a))) a x))
        rw [sliceModuleSumHomDesc_of, sliceModuleSumHomApp_of,
          sliceModuleSumHomDesc_of]
        rfl
      | add x y hx hy => simp only [map_add, hx, hy]
    homEquiv_naturality_right := by
      intro M N N' α β
      classical
      apply PresheafOfModules.hom_ext
      intro V
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change (sliceModuleSumHomRestrict U R (α ≫ β)).app V x =
        β.app (op V.unop.left) ((sliceModuleSumHomRestrict U R α).app V x)
      rw [sliceModuleSumHomRestrict_app, sliceModuleSumHomRestrict_app]
      rfl }

end Ladic
