/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Ladic.ProetaleZariskiModuleSite
public import Ladic.ProetaleLargeStructureRing
public import Ladic.ModuleLineFrameSheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous

/-! Zariski restriction of structural module sheaves. Coefficients remain
the exact restricted structural ring: ULift Γ(U,O), with the scheme
pullbacks, without an assumed identification with another ring sheaf. -/

@[expose] public noncomputable section
universe u v
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (X : Scheme.{u})

/-- The structural commutative ring sheaf restricted to open subschemes. -/
def proetaleZariskiStructureRing :
    Sheaf (Opens.grothendieckTopology X) CommRingCat.{u+1} :=
  ((opensToProetale X).sheafPushforwardContinuous CommRingCat.{u+1}
    (Opens.grothendieckTopology X) (ProEt.topology X)).obj
      (largeProetaleStructureRing X)

/-- Zariski restriction, retaining the structural module action and the
original section modules on every open subscheme. -/
def proetaleZariskiModuleRestriction :
    SheafOfModules.{v} (frameCoefficientRing (largeProetaleStructureRing X)) ⥤
      SheafOfModules.{v} (frameCoefficientRing (proetaleZariskiStructureRing X)) :=
  SheafOfModules.pushforward (F := opensToProetale X) (𝟙 _)

theorem proetaleZariskiStructureRing_obj (U : X.Opens) :
    ((proetaleZariskiStructureRing X).obj.obj (op U) : Type (u+1)) =
      ULift.{u+1} Γ(U.toScheme, ⊤) := rfl

theorem proetaleZariskiStructureRing_map {U V : X.Opens} (f : U ⟶ V)
    (a : (proetaleZariskiStructureRing X).obj.obj (op V)) :
    (proetaleZariskiStructureRing X).obj.map f.op a =
      ULift.up ((X.homOfLE f.le).appTop a.down) := rfl

theorem proetaleZariskiModuleRestriction_obj
    (M : SheafOfModules.{v} (frameCoefficientRing (largeProetaleStructureRing X)))
    (U : X.Opens) :
    (((proetaleZariskiModuleRestriction X).obj M).val.obj (op U) : Type v) =
      M.val.obj (op (ProEt.mk U.ι)) := rfl

/-- Restrictions are the module's restrictions along the open inclusion
in the pro-etale site. -/
theorem proetaleZariskiModuleRestriction_map
    (M : SheafOfModules.{v} (frameCoefficientRing (largeProetaleStructureRing X)))
    {U V : X.Opens} (f : U ⟶ V)
    (m : ((proetaleZariskiModuleRestriction X).obj M).val.obj (op V)) :
    ((proetaleZariskiModuleRestriction X).obj M).val.map f.op m =
      M.val.map ((opensToProetale X).map f).op m := rfl

end Ladic
