/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.AbelianSheafTorsor
import Mathlib.CategoryTheory.Sites.Continuous
import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic

/-! Torsors transport across equivalences of sites. Local nonemptiness
uses the original section sieve and the counit of the equivalence, not a
covering claim. -/
noncomputable section
namespace Ladic
open CategoryTheory Opposite
universe u₁ v₁ u₂ v₂ w
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  (e : D ≌ C) [e.functor.IsContinuous K J] [e.functor.IsDenseSubsite K J]
  {F : Sheaf J Ab.{w}}

def AbelianSheafTorsor.rebase (P : AbelianSheafTorsor F) :
    AbelianSheafTorsor ((e.functor.sheafPushforwardContinuous Ab.{w} K J).obj F) where
  carrier := (e.functor.sheafPushforwardContinuous (Type w) K J).obj P.carrier
  act a p := P.act a p
  zero_act p := P.zero_act p
  add_act a b p := P.add_act a b p
  act_naturality f a p := P.act_naturality (e.functor.op.map f) a p
  existsUnique_act p q := P.existsUnique_act p q
  locally_nonempty U := by
    apply (Functor.functorPushforward_mem_iff (G := e.functor) (J := K) (K := J)).mp
    apply J.superset_covering _ (P.locally_nonempty (e.functor.obj U))
    intro V f hp
    rw [Sieve.mem_functorPushforward_functor]
    change Nonempty (P.carrier.obj.obj (op (e.functor.obj (e.inverse.obj V))))
    exact hp.map (P.carrier.obj.map (e.counitIso.hom.app V).op)

theorem AbelianSheafTorsor.rebase_carrier (P : AbelianSheafTorsor F) :
    (P.rebase e).carrier =
      (e.functor.sheafPushforwardContinuous (Type w) K J).obj P.carrier := rfl

end Ladic
