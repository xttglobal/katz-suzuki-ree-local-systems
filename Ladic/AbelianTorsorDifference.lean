/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AbelianSheafTorsor

@[expose] public noncomputable section
open CategoryTheory Opposite
universe u v w
namespace Ladic.AbelianSheafTorsor
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {F : Sheaf J Ab.{w}} (P : AbelianSheafTorsor F)

/-- The unique group section carrying p to q. -/
def difference {U : Cᵒᵖ} (p q : P.carrier.obj.obj U) : F.obj.obj U :=
  (P.existsUnique_act p q).choose

theorem difference_act {U : Cᵒᵖ} (p q : P.carrier.obj.obj U) :
    P.act (P.difference p q) p = q := (P.existsUnique_act p q).choose_spec.1

theorem difference_eq {U : Cᵒᵖ} (p q : P.carrier.obj.obj U)
    (a : F.obj.obj U) (ha : P.act a p = q) : P.difference p q = a :=
  ((P.existsUnique_act p q).choose_spec.2 a ha).symm

@[simp] theorem difference_self {U : Cᵒᵖ} (p : P.carrier.obj.obj U) :
    P.difference p p = 0 := P.difference_eq p p 0 (P.zero_act p)

theorem difference_trans {U : Cᵒᵖ} (p q r : P.carrier.obj.obj U) :
    P.difference p r = P.difference p q + P.difference q r := by
  apply P.difference_eq
  rw [add_comm, P.add_act, P.difference_act, P.difference_act]

theorem difference_naturality {U V : Cᵒᵖ} (f : U ⟶ V)
    (p q : P.carrier.obj.obj U) :
    F.obj.map f (P.difference p q) =
      P.difference (P.carrier.obj.map f p) (P.carrier.obj.map f q) := by
  apply Eq.symm
  apply P.difference_eq
  exact (P.act_naturality f (P.difference p q) p).symm.trans
    (congrArg (P.carrier.obj.map f) (P.difference_act p q))

end Ladic.AbelianSheafTorsor
