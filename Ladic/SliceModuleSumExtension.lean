/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IndexedModuleSumTransport
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono

/-! The direct-sum extension from a slice category. Its summands are
indexed by all arrows to the specified object, with their original module
sections. Arbitrary restrictions transport these arrows by composition
and add images when arrows coincide. This is a presheaf-level
construction; its sheaf adjunction and exactness are separate endpoints.
-/

@[expose] public noncomputable section
namespace Ladic
open scoped DirectSum
attribute [local instance] Classical.typeDecidableEq
open CategoryTheory Opposite
universe u v w r
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Type u} [Category.{v} C] (U : C) (R : Cᵒᵖ ⥤ RingCat.{r})

def sliceModuleSumObj
    (M : PresheafOfModules.{max v w} ((Over.forget U).op ⋙ R)) (V : Cᵒᵖ) :
    ModuleCat.{max v w} (R.obj V) := by
  classical
  exact ModuleCat.of (R.obj V) (⨁ a : V.unop ⟶ U, M.obj (op (Over.mk a)))

def sliceModuleSumSemilinear
    (M : PresheafOfModules.{max v w} ((Over.forget U).op ⋙ R))
    {V W : Cᵒᵖ} (f : V ⟶ W) :
    sliceModuleSumObj U R M V →ₛₗ[(R.map f).hom] sliceModuleSumObj U R M W := by
  classical
  exact indexedModuleSumTransport (R.map f).hom (fun a => f.unop ≫ a)
    (fun a => M.restrictₛₗ
      (show Over.mk (f.unop ≫ a) ⟶ Over.mk a from Over.homMk f.unop rfl).op)

def sliceModuleSumMap
    (M : PresheafOfModules.{max v w} ((Over.forget U).op ⋙ R))
    {V W : Cᵒᵖ} (f : V ⟶ W) :
    sliceModuleSumObj U R M V ⟶
      (ModuleCat.restrictScalars (R.map f).hom).obj (sliceModuleSumObj U R M W) :=
  ModuleCat.ofHom
    (X := sliceModuleSumObj U R M V)
    (Y := (ModuleCat.restrictScalars (R.map f).hom).obj
      (sliceModuleSumObj U R M W)) {
    toAddHom := (sliceModuleSumSemilinear U R M f).toAddHom
    map_smul' := fun a x => (sliceModuleSumSemilinear U R M f).map_smulₛₗ a x }

theorem sliceModuleSumMap_of
    (M : PresheafOfModules.{max v w} ((Over.forget U).op ⋙ R))
    {V W : Cᵒᵖ} (f : V ⟶ W) (a : V.unop ⟶ U) (x : M.obj (op (Over.mk a))) :
    sliceModuleSumMap U R M f
        (DirectSum.of (fun b => M.obj (op (Over.mk b))) a x) =
      DirectSum.of (fun b => M.obj (op (Over.mk b))) (f.unop ≫ a)
        (M.map (show Over.mk (f.unop ≫ a) ⟶ Over.mk a from Over.homMk f.unop rfl).op x) := by
  classical
  let τ : ∀ b : V.unop ⟶ U,
      M.obj (op (Over.mk b)) →+ M.obj (op (Over.mk (f.unop ≫ b))) :=
    fun b => (M.map
      (show Over.mk (f.unop ≫ b) ⟶ Over.mk b from Over.homMk f.unop rfl).op).hom.toAddMonoidHom
  change indexedModuleSumAddTransport
    (M := fun b : V.unop ⟶ U => M.obj (op (Over.mk b)))
    (N := fun b : W.unop ⟶ U => M.obj (op (Over.mk b)))
    (fun b => f.unop ≫ b) τ
    (DirectSum.of (fun b => M.obj (op (Over.mk b))) a x) = _
  exact indexedModuleSumAddTransport_of
    (M := fun b : V.unop ⟶ U => M.obj (op (Over.mk b)))
    (N := fun b : W.unop ⟶ U => M.obj (op (Over.mk b)))
    (fun b => f.unop ≫ b) τ a x

/-- Transport a whole generator across an equality of its arrow index. The
proof substitutes the abstract arrow, preserving the dependent section type. -/
theorem sliceModuleSumGenerator_transport
    (M : PresheafOfModules.{max v w} ((Over.forget U).op ⋙ R))
    {X Y : C} (f : Y ⟶ X) (a : X ⟶ U) (b : Y ⟶ U)
    (h : f ≫ a = b) (x : M.obj (op (Over.mk a))) :
    DirectSum.of (fun c : Y ⟶ U => M.obj (op (Over.mk c))) (f ≫ a)
        (M.map (show Over.mk (f ≫ a) ⟶ Over.mk a from Over.homMk f rfl).op x) =
      DirectSum.of (fun c : Y ⟶ U => M.obj (op (Over.mk c))) b
        (M.map (show Over.mk b ⟶ Over.mk a from Over.homMk f h).op x) := by
  subst b
  rfl

def sliceModuleSumPresheaf
    (M : PresheafOfModules.{max v w} ((Over.forget U).op ⋙ R)) :
    PresheafOfModules.{max v w} R where
  obj := sliceModuleSumObj U R M
  map := sliceModuleSumMap U R M
  map_id V := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change sliceModuleSumMap U R M (𝟙 V) x = x
    induction x using DirectSum.induction_on with
    | zero => simp only [map_zero]
    | of a x =>
      rw [sliceModuleSumMap_of]
      change DirectSum.of (fun b : V.unop ⟶ U => M.obj (op (Over.mk b)))
        (𝟙 V.unop ≫ a)
        (M.map (show Over.mk (𝟙 V.unop ≫ a) ⟶ Over.mk a from
          Over.homMk (𝟙 V.unop) rfl).op x) = _
      rw [sliceModuleSumGenerator_transport U R M (𝟙 V.unop) a a
        (Category.id_comp a) x]
      have he : (show Over.mk a ⟶ Over.mk a from
          Over.homMk (𝟙 V.unop) (Category.id_comp a)) = 𝟙 (Over.mk a) := by
        ext
        rfl
      rw [he]
      change DirectSum.of (fun b => M.obj (op (Over.mk b))) a
        (M.map (𝟙 (op (Over.mk a))) x) = _
      rw [M.map_id]
      rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  map_comp {V W Z} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change sliceModuleSumMap U R M (f ≫ g) x =
      sliceModuleSumMap U R M g (sliceModuleSumMap U R M f x)
    induction x using DirectSum.induction_on with
    | zero => simp only [map_zero]
    | of a x =>
      rw [sliceModuleSumMap_of, sliceModuleSumMap_of, sliceModuleSumMap_of]
      change DirectSum.of (fun b => M.obj (op (Over.mk b)))
          ((g.unop ≫ f.unop) ≫ a)
          (M.map (show Over.mk ((g.unop ≫ f.unop) ≫ a) ⟶ Over.mk a from
            Over.homMk (g.unop ≫ f.unop) rfl).op x) = _
      rw [sliceModuleSumGenerator_transport U R M (g.unop ≫ f.unop) a
        (g.unop ≫ (f.unop ≫ a)) (Category.assoc _ _ _) x]
      let i : Over.mk (f.unop ≫ a) ⟶ Over.mk a := Over.homMk f.unop rfl
      let j : Over.mk (g.unop ≫ (f.unop ≫ a)) ⟶ Over.mk (f.unop ≫ a) :=
        Over.homMk g.unop rfl
      have he : (show Over.mk (g.unop ≫ (f.unop ≫ a)) ⟶ Over.mk a from
          Over.homMk (g.unop ≫ f.unop) (Category.assoc _ _ _)) = j ≫ i := by
        ext
        rfl
      rw [he]
      change DirectSum.of (fun b => M.obj (op (Over.mk b)))
        (g.unop ≫ (f.unop ≫ a)) (M.map (i.op ≫ j.op) x) = _
      exact congrArg
        (DirectSum.of (fun b => M.obj (op (Over.mk b))) (g.unop ≫ (f.unop ≫ a)))
        (M.map_comp_apply i.op j.op x)
    | add x y hx hy => simp only [map_add, hx, hy]

def sliceModuleSumHomApp
    {M N : PresheafOfModules.{max v w} ((Over.forget U).op ⋙ R)}
    (α : M ⟶ N) (V : Cᵒᵖ) :
    sliceModuleSumObj U R M V ⟶ sliceModuleSumObj U R N V :=
  ModuleCat.ofHom (DirectSum.lmap (fun a : V.unop ⟶ U =>
    (α.app (op (Over.mk a))).hom))

theorem sliceModuleSumHomApp_of
    {M N : PresheafOfModules.{max v w} ((Over.forget U).op ⋙ R)}
    (α : M ⟶ N) (V : Cᵒᵖ) (a : V.unop ⟶ U)
    (x : M.obj (op (Over.mk a))) :
    sliceModuleSumHomApp U R α V
        (DirectSum.of (fun b => M.obj (op (Over.mk b))) a x) =
      DirectSum.of (fun b => N.obj (op (Over.mk b))) a
        (α.app (op (Over.mk a)) x) := by
  classical
  let τ : ∀ b : V.unop ⟶ U,
      M.obj (op (Over.mk b)) →+ N.obj (op (Over.mk b)) :=
    fun b => (α.app (op (Over.mk b))).hom.toAddMonoidHom
  change DirectSum.map
    (α := fun b : V.unop ⟶ U => M.obj (op (Over.mk b)))
    (β := fun b : V.unop ⟶ U => N.obj (op (Over.mk b))) τ
    (DirectSum.of (fun b => M.obj (op (Over.mk b))) a x) = _
  exact DirectSum.map_of τ a x

def sliceModuleSumHom
    {M N : PresheafOfModules.{max v w} ((Over.forget U).op ⋙ R)}
    (α : M ⟶ N) : sliceModuleSumPresheaf U R M ⟶ sliceModuleSumPresheaf U R N where
  app := sliceModuleSumHomApp U R α
  naturality {V W} f := by
    classical
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change sliceModuleSumHomApp U R α W (sliceModuleSumMap U R M f x) =
      sliceModuleSumMap U R N f (sliceModuleSumHomApp U R α V x)
    induction x using DirectSum.induction_on with
    | zero => simp only [map_zero]
    | of a x =>
      change sliceModuleSumHomApp U R α W
          (sliceModuleSumMap U R M f (DirectSum.of _ a x)) =
        sliceModuleSumMap U R N f
          (sliceModuleSumHomApp U R α V (DirectSum.of _ a x))
      rw [sliceModuleSumMap_of, sliceModuleSumHomApp_of,
        sliceModuleSumHomApp_of, sliceModuleSumMap_of]
      exact congrArg (DirectSum.of (fun b => N.obj (op (Over.mk b))) (f.unop ≫ a))
        (PresheafOfModules.naturality_apply α
          (show Over.mk (f.unop ≫ a) ⟶ Over.mk a from Over.homMk f.unop rfl).op x)
    | add x y hx hy => simp only [map_add, hx, hy]

def sliceModuleSumFunctor :
    PresheafOfModules.{max v w} ((Over.forget U).op ⋙ R) ⥤
      PresheafOfModules.{max v w} R where
  obj := sliceModuleSumPresheaf U R
  map := sliceModuleSumHom U R
  map_id M := by
    apply PresheafOfModules.hom_ext
    intro V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply DFinsupp.ext
    intro a
    rfl
  map_comp α β := by
    apply PresheafOfModules.hom_ext
    intro V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply DFinsupp.ext
    intro a
    rfl

instance sliceModuleSumFunctor_preservesMonomorphisms :
    (sliceModuleSumFunctor U R).PreservesMonomorphisms where
  preserves α hα := by
    letI := hα
    apply PresheafOfModules.mono_of_injective
    intro V
    exact (DirectSum.lmap_injective _).mpr
      (fun a => PresheafOfModules.injective_of_mono α (op (Over.mk a)))

end Ladic
