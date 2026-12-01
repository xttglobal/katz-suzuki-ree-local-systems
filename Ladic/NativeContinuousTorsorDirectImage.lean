/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.AbelianSheafTorsor
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-! Direct image of a torsor through an original continuous map,
whenever its direct-image carrier is locally nonempty. All sections and
actions remain the original ones. This criterion is verified
geometrically by finite-chart frame spreading for the original proper
cubic. -/
noncomputable section
namespace Ladic
open CategoryTheory Opposite TopologicalSpace
universe u
set_option autoImplicit false
variable {X Y : TopCat.{u}} (f : X ⟶ Y)
  (F : Sheaf (Opens.grothendieckTopology X) Ab.{u})

def nativeContinuousTorsorDirectImage (P : AbelianSheafTorsor F)
    (h : ∀ U : Opens Y, sheafSectionsSieve
      ((TopCat.Sheaf.pushforward (Type u) f).obj P.carrier) U ∈
        Opens.grothendieckTopology Y U) :
    AbelianSheafTorsor ((TopCat.Sheaf.pushforward Ab.{u} f).obj F) where
  carrier := (TopCat.Sheaf.pushforward (Type u) f).obj P.carrier
  act {U} := P.act (U := (Opens.map f).op.obj U)
  zero_act p := P.zero_act p
  add_act a b p := P.add_act a b p
  act_naturality g a p := P.act_naturality ((Opens.map f).op.map g) a p
  existsUnique_act p q := P.existsUnique_act p q
  locally_nonempty := h

theorem nativeContinuousTorsorDirectImage_carrier (P : AbelianSheafTorsor F)
    (h : ∀ U : Opens Y, sheafSectionsSieve
      ((TopCat.Sheaf.pushforward (Type u) f).obj P.carrier) U ∈
        Opens.grothendieckTopology Y U) :
    (nativeContinuousTorsorDirectImage f F P h).carrier =
      (TopCat.Sheaf.pushforward (Type u) f).obj P.carrier := rfl

end Ladic
