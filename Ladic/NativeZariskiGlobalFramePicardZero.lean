/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeGeometricLineFrameClass

/-! A global point of the original frame torsor forces its Picard class
to vanish. -/
noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
  TopologicalSpace AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
local instance (X : TopCat.{u}) :
    HasExt.{u} (Sheaf (Opens.grothendieckTopology X) Ab.{u}) :=
  IsGrothendieckAbelian.hasExt _

theorem nativeZariskiTorsorClass_zero_of_global_point
    {X : TopCat.{u}} (F : Sheaf (Opens.grothendieckTopology X) Ab.{u})
    (P : AbelianSheafTorsor F)
    (p : P.carrier.obj.obj (op (⊤ : Opens X))) :
    nativeSheafHOneTorsorClass F P = 0 := by
  let x := nativeSheafHOneTorsorClass F P
  let S := injectiveCokernelSequence F
  let hS := injectiveCokernelSequence_shortExact F
  let q := (nativeSheafHOneTorsorClassHom F P).hom.hom.app (op (⊤ : Opens X)) p
  let b (U : (Opens X)ᵒᵖ) : S.X₂.obj.obj U :=
    S.X₂.obj.map (homOfLE (le_top : U.unop ≤ ⊤)).op q.1
  have hb {U V : (Opens X)ᵒᵖ} (f : U ⟶ V) : S.X₂.obj.map f (b U) = b V := by
    rw [show b U = S.X₂.obj.map (homOfLE le_top).op q.1 from rfl,
      show b V = S.X₂.obj.map (homOfLE le_top).op q.1 from rfl,
      ← Functor.map_comp_apply]
    exact congrArg (fun k : V.unop ⟶ (⊤ : Opens X) => S.X₂.obj.map k.op q.1)
      (Subsingleton.elim _ _)
  let a := integerSheafHomOfSections S.X₂ b hb
  have ha : a ≫ S.g = sheafH1PresentationMap F x := by
    apply integerSheafHom_ext
    intro U
    change S.g.hom.app U (a.hom.app U (constantIntegerSheafOne U)) = _
    rw [integerSheafHomOfSections_apply]
    have hn := ConcreteCategory.congr_hom
      (S.g.hom.naturality (homOfLE (le_top : U.unop ≤ ⊤)).op) q.1
    change S.g.hom.app U (S.X₂.obj.map (homOfLE (le_top : U.unop ≤ ⊤)).op q.1) =
      S.X₃.obj.map (homOfLE (le_top : U.unop ≤ ⊤)).op
        (S.g.hom.app (op (⊤ : Opens X)) q.1) at hn
    have hq : S.g.hom.app (op (⊤ : Opens X)) q.1 =
        sheafH1CokernelSection F x (op (⊤ : Opens X)) := q.2
    exact hn.trans ((congrArg
      (S.X₃.obj.map (homOfLE (le_top : U.unop ≤ ⊤)).op) hq).trans
        (sheafH1CokernelSection_naturality F x _))
  change x = 0
  rw [← sheafH1PresentationMap_boundary F x, ← ha,
    ← Ext.mk₀_comp_mk₀_assoc, hS.comp_extClass, Ext.comp_zero]

theorem nativeGeometricPicardMk_zero_of_global_frame
    (X : Scheme.{u}) (M : NativeGeometricLine X)
    (p : (nativeGeometricLineFrameTorsor X M).carrier.obj.obj (op (⊤ : X.Opens))) :
    nativeGeometricPicardMk X M = 0 := by
  have hz := nativeZariskiTorsorClass_zero_of_global_point
    (ringUnitsSheaf X.sheaf) (nativeGeometricLineFrameTorsor X M) p
  have h := nativeGeometricLineFrameTorsor_picardClass X M
  rw [hz, (nativeZariskiHOneGeometricPicardAddEquiv X).map_zero] at h
  exact h.symm

end Ladic
