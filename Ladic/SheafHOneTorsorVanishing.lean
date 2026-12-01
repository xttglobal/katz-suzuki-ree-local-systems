/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SheafH1FiberEquality
public import Ladic.AbelianTorsorDifference

/-! Global sections of additive torsors force vanishing in Mathlib's
Ext-defined H¹. Only faithfulness of its fiber-torsor construction is
used. -/

@[expose] public noncomputable section
universe u v w
namespace Ladic
open CategoryTheory CategoryTheory.Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

def AbelianSheafTorsor.homOfCompatibleSections {F : Sheaf J Ab.{w}}
    (P Q : AbelianSheafTorsor F)
    (p : ∀ U : Cᵒᵖ, P.carrier.obj.obj U)
    (q : ∀ U : Cᵒᵖ, Q.carrier.obj.obj U)
    (hp : ∀ {U V : Cᵒᵖ} (f : U ⟶ V), P.carrier.obj.map f (p U) = p V)
    (hq : ∀ {U V : Cᵒᵖ} (f : U ⟶ V), Q.carrier.obj.map f (q U) = q V) :
    AbelianSheafTorsor.Hom P Q where
  hom := ⟨{
    app U := ↾fun x => Q.act (P.difference (p U) x) (q U)
    naturality := by
      intro U V f
      ext x
      change Q.act (P.difference (p V) (P.carrier.obj.map f x)) (q V) =
        Q.carrier.obj.map f (Q.act (P.difference (p U) x) (q U))
      rw [Q.act_naturality, P.difference_naturality, hp f, hq f] }⟩
  equivariant {U} a x := by
    have hd : P.difference (p U) (P.act a x) = a + P.difference (p U) x := by
      apply P.difference_eq
      rw [P.add_act, P.difference_act]
    change Q.act (P.difference (p U) (P.act a x)) (q U) =
      Q.act a (Q.act (P.difference (p U) x) (q U))
    rw [hd, Q.add_act]

def AbelianSheafTorsor.homOfTerminalSections {F : Sheaf J Ab.{w}}
    {T : C} (hT : IsTerminal T) (P Q : AbelianSheafTorsor F)
    (p : P.carrier.obj.obj (op T)) (q : Q.carrier.obj.obj (op T)) :
    AbelianSheafTorsor.Hom P Q :=
  P.homOfCompatibleSections Q
    (fun U => P.carrier.obj.map (hT.from U.unop).op p)
    (fun U => Q.carrier.obj.map (hT.from U.unop).op q)
    (by
      intro U V f
      rw [← Functor.map_comp_apply]
      change P.carrier.obj.map (f.unop ≫ hT.from U.unop).op p = _
      exact congrArg (fun k : V.unop ⟶ T => P.carrier.obj.map k.op p)
        (hT.hom_ext _ _))
    (by
      intro U V f
      rw [← Functor.map_comp_apply]
      change Q.carrier.obj.map (f.unop ≫ hT.from U.unop).op q = _
      exact congrArg (fun k : V.unop ⟶ T => Q.carrier.obj.map k.op q)
        (hT.hom_ext _ _))

theorem sheafHOne_subsingleton_of_torsor_sections
    [EnoughInjectives (Sheaf J Ab.{max u v})]
    [HasExt.{max u v} (Sheaf J Ab.{max u v})]
    (F : Sheaf J Ab.{max u v}) {T : C} (hT : IsTerminal T)
    (h : ∀ P : AbelianSheafTorsor F, Nonempty (P.carrier.obj.obj (op T))) :
    Subsingleton (Sheaf.H.{max u v,max u v} F 1) := by
  constructor
  intro x y
  exact sheafH1FiberTorsor_class_eq_of_hom F x y
    (AbelianSheafTorsor.homOfTerminalSections hT
      (sheafH1FiberTorsor F x) (sheafH1FiberTorsor F y)
      (h (sheafH1FiberTorsor F x)).some (h (sheafH1FiberTorsor F y)).some)

end Ladic
