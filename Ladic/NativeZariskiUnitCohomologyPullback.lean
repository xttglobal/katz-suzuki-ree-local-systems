/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.LargeAbSheafPullback
public import Ladic.KummerSheafStructure
public import Ladic.InverseImageConstantIntegerSections
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-! Zariski Ext pullback of the original structure-ring units, in the
scheme universe. The coefficient map is the scheme structure morphism on
units; no Picard classification defines this map. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

local instance (X : Scheme.{u}) :
    HasExt.{u} (Sheaf (Opens.grothendieckTopology X) Ab.{u}) :=
  IsGrothendieckAbelian.hasExt _

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

def nativeZariskiAbInverseImage :
    Sheaf (Opens.grothendieckTopology Y) Ab.{u} ⥤
      Sheaf (Opens.grothendieckTopology X) Ab.{u} :=
  (Opens.map f.base).sheafPullback Ab.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)

def nativeZariskiAbInverseImageAdjunction : nativeZariskiAbInverseImage f ⊣
    (Opens.map f.base).sheafPushforwardContinuous Ab.{u}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X) :=
  (Opens.map f.base).sheafAdjunctionContinuous Ab.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)

instance nativeZariskiAbInverseImage_isLeftAdjoint :
    (nativeZariskiAbInverseImage f).IsLeftAdjoint :=
  (nativeZariskiAbInverseImageAdjunction f).isLeftAdjoint

instance nativeZariskiAbInverseImage_preservesFiniteLimits :
    PreservesFiniteLimits (nativeZariskiAbInverseImage f) := by
  haveI := largeAbLan_preservesFiniteLimits.{u,u} (Opens.map f.base)
  exact Functor.sheafPullbackConstruction.preservesFiniteLimits
    (Opens.map f.base) Ab.{u} (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)

instance nativeZariskiAbInverseImage_preservesFiniteColimits :
    PreservesFiniteColimits (nativeZariskiAbInverseImage f) := inferInstance

instance nativeZariskiAbInverseImage_additive :
    (nativeZariskiAbInverseImage f).Additive :=
  Functor.additive_of_preserves_binary_products _

def nativeZariskiTopIsTerminal (X : Scheme.{u}) : IsTerminal (⊤ : X.Opens) :=
  IsTerminal.ofUniqueHom (fun U => homOfLE le_top) (fun U i => Subsingleton.elim _ _)

def nativeZariskiPreimageTopIsTerminal : IsTerminal ((Opens.map f.base).obj ⊤) :=
  IsTerminal.ofUniqueHom (fun U => homOfLE le_top) (fun U i => Subsingleton.elim _ _)

def nativeZariskiAbInverseImageIntegerIso :
    (nativeZariskiAbInverseImage f).obj
      (constantIntegerSheaf (J := Opens.grothendieckTopology Y)) ≅
      constantIntegerSheaf (J := Opens.grothendieckTopology X) :=
  inverseImageConstantIntegerIso (Opens.map f.base) (nativeZariskiTopIsTerminal Y)
    (nativeZariskiPreimageTopIsTerminal f) (nativeZariskiAbInverseImageAdjunction f)

def nativeZariskiCohomologyPullback
    (F : Sheaf (Opens.grothendieckTopology Y) Ab.{u}) (n : ℕ) :
    Sheaf.H.{u,u} F n →+ Sheaf.H.{u,u} ((nativeZariskiAbInverseImage f).obj F) n :=
  ((Ext.mk₀ (nativeZariskiAbInverseImageIntegerIso f).inv).precomp _ (zero_add n)).comp
    ((nativeZariskiAbInverseImage f).mapExtAddHom _ F n)

def nativeZariskiUnitBaseChange : ringUnitsSheaf Y.sheaf ⟶
    ((Opens.map f.base).sheafPushforwardContinuous Ab.{u}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj
        (ringUnitsSheaf X.sheaf) :=
  ⟨Functor.whiskerRight f.c ringUnitsAdditiveFunctor⟩

theorem nativeZariskiUnitBaseChange_app (U : Y.Opens) (a : Γ(Y,U)ˣ) :
    (nativeZariskiUnitBaseChange f).hom.app (op U) (Additive.ofMul a) =
      Additive.ofMul (Units.map (f.app U).hom.toMonoidHom a) := rfl

def nativeZariskiUnitInverseImageMap :
    (nativeZariskiAbInverseImage f).obj (ringUnitsSheaf Y.sheaf) ⟶
      ringUnitsSheaf X.sheaf :=
  ((nativeZariskiAbInverseImageAdjunction f).homEquiv _ _).symm
    (nativeZariskiUnitBaseChange f)

theorem nativeZariskiUnitInverseImageMap_transpose :
    (nativeZariskiAbInverseImageAdjunction f).homEquiv _ _
        (nativeZariskiUnitInverseImageMap f) = nativeZariskiUnitBaseChange f :=
  ((nativeZariskiAbInverseImageAdjunction f).homEquiv _ _).apply_symm_apply _

def nativeZariskiUnitCohomologyPullback (n : ℕ) :
    Sheaf.H.{u,u} (ringUnitsSheaf Y.sheaf) n →+
      Sheaf.H.{u,u} (ringUnitsSheaf X.sheaf) n :=
  (Sheaf.H.map.{u,u} (nativeZariskiUnitInverseImageMap f) n).comp
    (nativeZariskiCohomologyPullback f (ringUnitsSheaf Y.sheaf) n)

theorem nativeZariskiAbInverseImageInteger_unit_one (U : Y.Opens) :
    (nativeZariskiAbInverseImageIntegerIso f).hom.hom.app
        (op ((Opens.map f.base).obj U))
        (((nativeZariskiAbInverseImageAdjunction f).unit.app
          (constantIntegerSheaf (J := Opens.grothendieckTopology Y))).hom.app (op U)
            (constantIntegerSheafOne (op U))) =
      constantIntegerSheafOne (op ((Opens.map f.base).obj U)) :=
  inverseImageConstantInteger_unit_one (Opens.map f.base)
    (nativeZariskiTopIsTerminal Y) (nativeZariskiPreimageTopIsTerminal f)
    (nativeZariskiAbInverseImageAdjunction f) U

theorem nativeZariskiAbInverseImageInteger_inv_one (U : Y.Opens) :
    ((nativeZariskiAbInverseImageAdjunction f).unit.app
        (constantIntegerSheaf (J := Opens.grothendieckTopology Y))).hom.app (op U)
        (constantIntegerSheafOne (op U)) =
      (nativeZariskiAbInverseImageIntegerIso f).inv.hom.app
        (op ((Opens.map f.base).obj U))
        (constantIntegerSheafOne (op ((Opens.map f.base).obj U))) := by
  let e := nativeZariskiAbInverseImageIntegerIso f
  let V := op ((Opens.map f.base).obj U)
  let a := ((nativeZariskiAbInverseImageAdjunction f).unit.app
    (constantIntegerSheaf (J := Opens.grothendieckTopology Y))).hom.app (op U)
      (constantIntegerSheafOne (op U))
  have hi : e.inv.hom.app V (e.hom.hom.app V a) = a :=
    congrArg (fun k => k.hom.app V a) e.hom_inv_id
  exact hi.symm.trans (congrArg (e.inv.hom.app V)
    (nativeZariskiAbInverseImageInteger_unit_one f U))

end Ladic
