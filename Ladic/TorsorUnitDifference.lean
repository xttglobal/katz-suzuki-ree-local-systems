/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AbelianSheafTorsor
public import Ladic.KummerSheafStructure

@[expose] public noncomputable section

universe u v w
namespace Ladic
open CategoryTheory Opposite
variable {C : Type w} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{u}) (P : AbelianSheafTorsor (ringUnitsSheaf R))

/-- The unique structural unit carrying one torsor section to another. -/
def torsorUnitDifference {U : Cᵒᵖ} (p q : P.carrier.obj.obj U) : (R.obj.obj U)ˣ :=
  (((P.existsUnique_act p q).choose : (ringUnitsSheaf R).obj.obj U) :
    Additive ((R.obj.obj U)ˣ)).toMul

theorem torsorUnitDifference_act {U : Cᵒᵖ} (p q : P.carrier.obj.obj U) :
    P.act (Additive.ofMul (torsorUnitDifference R P p q)) p = q :=
  (P.existsUnique_act p q).choose_spec.1

theorem torsorUnitDifference_eq {U : Cᵒᵖ} (p q : P.carrier.obj.obj U)
    (a : (R.obj.obj U)ˣ) (h : P.act (Additive.ofMul a) p = q) :
    torsorUnitDifference R P p q = a := by
  have := (P.existsUnique_act p q).choose_spec.2 (Additive.ofMul a) h
  exact (congrArg (fun b : Additive ((R.obj.obj U)ˣ) => b.toMul) this).symm

@[simp] theorem torsorUnitDifference_self {U : Cᵒᵖ} (p : P.carrier.obj.obj U) :
    torsorUnitDifference R P p p = 1 :=
  torsorUnitDifference_eq R P p p 1 (P.zero_act p)

theorem torsorUnitDifference_restrict {U V : Cᵒᵖ} (f : U ⟶ V)
    (p q : P.carrier.obj.obj U) :
    torsorUnitDifference R P (P.carrier.obj.map f p) (P.carrier.obj.map f q) =
      Units.map (R.obj.map f).hom.toMonoidHom (torsorUnitDifference R P p q) := by
  apply torsorUnitDifference_eq
  exact (P.act_naturality f (Additive.ofMul (torsorUnitDifference R P p q)) p).symm.trans
    (congrArg (P.carrier.obj.map f) (torsorUnitDifference_act R P p q))

theorem torsorUnitDifference_act_right {U : Cᵒᵖ}
    (p q : P.carrier.obj.obj U) (a : (R.obj.obj U)ˣ) :
    torsorUnitDifference R P p (P.act (Additive.ofMul a) q) =
      a * torsorUnitDifference R P p q := by
  apply torsorUnitDifference_eq
  exact (P.add_act (Additive.ofMul a)
    (Additive.ofMul (torsorUnitDifference R P p q)) p).trans
      (congrArg (P.act (Additive.ofMul a)) (torsorUnitDifference_act R P p q))

end Ladic
