/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AbelianSheafTorsorTransport
public import Mathlib.CategoryTheory.Sites.CoverLifting

/-! Torsor restriction along a continuous and cocontinuous functor. The
local-section covering sieve is pulled back. -/

@[expose] public noncomputable section
open CategoryTheory Opposite
universe u v u' v' w
namespace Ladic
set_option backward.isDefEq.respectTransparency false

def AbelianSheafTorsor.precompose
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (F : C ⥤ D) [F.IsContinuous J K] [F.IsCocontinuous J K]
    {A : Sheaf K Ab.{w}} (P : AbelianSheafTorsor A) :
    AbelianSheafTorsor ((F.sheafPushforwardContinuous Ab.{w} J K).obj A) where
  carrier := (F.sheafPushforwardContinuous (Type w) J K).obj P.carrier
  act a p := P.act a p
  zero_act p := P.zero_act p
  add_act a b p := P.add_act a b p
  act_naturality f a p := P.act_naturality (F.op.map f) a p
  existsUnique_act p q := P.existsUnique_act p q
  locally_nonempty U := F.cover_lift J K (P.locally_nonempty (F.obj U))

end Ladic
