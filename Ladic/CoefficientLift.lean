/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IntegralSheaf
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Algebra.Category.ModuleCat.Ulift

@[expose] public section

/-! The coefficient-universe enlargement preserves continuous coefficient functions. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v w
namespace Ladic
variable {T : Type u} [TopologicalSpace T] {K : Type v} [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K]

/-- Coefficient functions into a universe lift are the same ring of functions. -/
def continuousCoefficientLiftEquiv : C(T, ULift.{w} K) ≃+* C(T, K) where
  toFun f := ⟨fun x => (f x).down, continuous_uliftDown.comp f.continuous⟩
  invFun f := ⟨fun x => ULift.up (f x), continuous_uliftUp.comp f.continuous⟩
  left_inv f := by ext x; rfl
  right_inv f := by ext x; rfl
  map_add' f g := rfl
  map_mul' f g := rfl

theorem continuousCoefficientLiftEquiv_comp {S : Type*} [TopologicalSpace S]
    (f : C(T, ULift.{w} K)) (g : C(S, T)) :
    continuousCoefficientLiftEquiv (f.comp g) =
      (continuousCoefficientLiftEquiv f).comp g := rfl
end Ladic

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{u}} {K : Type v} [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K]

noncomputable def coefficientModuleLiftObj
    (M : SheafOfModules.{max u v} (coefficientRing X K)) (U : X.ProEtᵒᵖ) :
    ModuleCat (C(U.unop.left, ULift.{u + 1} K)) :=
  (ModuleCat.restrictScalars
    (continuousCoefficientLiftEquiv (T := U.unop.left) (K := K)).toRingHom).obj
      ((ModuleCat.uliftFunctor.{u + 1} (C(U.unop.left, K))).obj (M.val.obj U))

/-- Enlarge the universe of a coefficient module sheaf, preserving its sections
and restriction maps via ULift. -/
noncomputable def liftCoefficientModule
    (M : SheafOfModules.{max u v} (coefficientRing X K)) :
    SheafOfModules.{max (u + 1) v} (coefficientRing X (ULift.{u + 1} K)) where
  val.obj U := coefficientModuleLiftObj M U
  val.map {U V} g := ModuleCat.ofHom
    (X := coefficientModuleLiftObj M U)
    (Y := (ModuleCat.restrictScalars ((coefficientRing X (ULift.{u + 1} K)).obj.map g).hom).obj
      (coefficientModuleLiftObj M V)) {
    toFun := fun s => ULift.up (M.val.map g s.down)
    map_add' := by intro s t; apply ULift.ext; exact map_add _ _ _
    map_smul' := by
      intro r s
      apply ULift.ext
      exact M.val.map_smul g (continuousCoefficientLiftEquiv r) s.down }
  val.map_id U := by
    ext s
    apply ULift.ext
    change M.val.map (𝟙 U) s.down = s.down
    rw [M.val.map_id]
    rfl
  val.map_comp f g := by ext s; exact congrArg ULift.up (M.val.map_comp_apply f g s.down)
  isSheaf := ((sheafCompose (ProEt.topology X) AddCommGrpCat.uliftFunctor.{u + 1}).obj
    ((SheafOfModules.toSheaf _).obj M)).property
end Ladic

namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
variable (X : Scheme.{u}) (K : Type v) [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K]

noncomputable def coefficientModuleLiftFunctor :
    SheafOfModules.{max u v} (coefficientRing X K) ⥤
      SheafOfModules.{max (u + 1) v} (coefficientRing X (ULift.{u + 1} K)) where
  obj := liftCoefficientModule
  map {M N} f := {
    val.app U := ModuleCat.ofHom
      (X := coefficientModuleLiftObj M U) (Y := coefficientModuleLiftObj N U) {
      toFun := fun s => ULift.up (f.val.app U s.down)
      map_add' := by intro s t; apply ULift.ext; exact map_add _ _ _
      map_smul' := by
        intro r s
        apply ULift.ext
        exact (f.val.app U).hom.map_smul (continuousCoefficientLiftEquiv r) s.down }
    val.naturality {U V} g := by
      ext s
      exact congrArg ULift.up (PresheafOfModules.naturality_apply f.val g s.down) }
  map_id M := by ext U s; rfl
  map_comp f g := by ext U s; rfl

/-- Universe enlargement loses no morphisms between the original module sheaves. -/
noncomputable def coefficientModuleLiftFullyFaithful :
    (coefficientModuleLiftFunctor X K).FullyFaithful where
  preimage {M N} f := {
    val.app U := ModuleCat.ofHom (X := M.val.obj U) (Y := N.val.obj U) {
      toFun := fun s => (f.val.app U (ULift.up s)).down
      map_add' := by
        intro s t
        exact congrArg ULift.down ((f.val.app U).hom.map_add (ULift.up s) (ULift.up t))
      map_smul' := by
        intro r s
        exact congrArg ULift.down ((f.val.app U).hom.map_smul
          (continuousCoefficientLiftEquiv.symm r) (ULift.up s)) }
    val.naturality {U V} g := by
      ext s
      exact congrArg ULift.down (PresheafOfModules.naturality_apply f.val g (ULift.up s)) }
  map_preimage f := by ext U s; rfl
  preimage_map f := by ext U s; rfl

/-- On additive sheaves this is exactly Mathlib's universe lift. -/
noncomputable def liftCoefficientModule_toSheafIso
    (M : SheafOfModules.{max u v} (coefficientRing X K)) :
    (SheafOfModules.toSheaf _).obj (liftCoefficientModule M) ≅
      (sheafCompose (ProEt.topology X) AddCommGrpCat.uliftFunctor.{u + 1}).obj
        ((SheafOfModules.toSheaf _).obj M) := Iso.refl _
end Ladic

namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (X : Scheme.{u}) (K : Type v) [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K]

/-- The universe lift carries the coefficient line to the lifted coefficient line. -/
noncomputable def coefficientModuleLiftUnitIso :
    liftCoefficientModule (SheafOfModules.unit (coefficientRing X K)) ≅
      SheafOfModules.unit (coefficientRing X (ULift.{u + 1} K)) where
  hom.val.app U := ModuleCat.ofHom
    (X := coefficientModuleLiftObj (SheafOfModules.unit (coefficientRing X K)) U)
    (Y := (SheafOfModules.unit (coefficientRing X (ULift.{u + 1} K))).val.obj U) {
      toFun := fun s => continuousCoefficientLiftEquiv.symm s.down
      map_add' := by intro s t; exact map_add _ _ _
      map_smul' := by intro r s; rfl }
  hom.val.naturality g := by ext s; rfl
  inv.val.app U := ModuleCat.ofHom
    (X := (SheafOfModules.unit (coefficientRing X (ULift.{u + 1} K))).val.obj U)
    (Y := coefficientModuleLiftObj (SheafOfModules.unit (coefficientRing X K)) U) {
      toFun := fun s => ULift.up (continuousCoefficientLiftEquiv s)
      map_add' := by intro s t; rfl
      map_smul' := by intro r s; rfl }
  inv.val.naturality g := by ext; rfl
  hom_inv_id := by ext U s; rfl
  inv_hom_id := by ext U; rfl
end Ladic
