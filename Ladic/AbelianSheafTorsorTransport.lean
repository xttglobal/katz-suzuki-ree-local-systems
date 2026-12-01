/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AbelianSheafTorsor

@[expose] public noncomputable section

universe u v w
namespace Ladic
open CategoryTheory Opposite
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {F G : Sheaf J Ab.{w}}

/-- Transport the acting sheaf through an isomorphism; the torsor's
underlying sheaf and its local sections remain the same. -/
def AbelianSheafTorsor.restrictIso (P : AbelianSheafTorsor G) (e : F ≅ G) :
    AbelianSheafTorsor F where
  carrier := P.carrier
  act a p := P.act (e.hom.hom.app _ a) p
  zero_act {U} p := by
    change P.act (e.hom.hom.app U 0) p = p
    rw [map_zero]
    exact P.zero_act p
  add_act {U} a b p := by
    change P.act (e.hom.hom.app U (a + b)) p = _
    rw [map_add]
    exact P.add_act _ _ p
  act_naturality {U V} f a p := by
    have hn : G.obj.map f (e.hom.hom.app U a) = e.hom.hom.app V (F.obj.map f a) :=
      (congrArg (fun k => k a) (e.hom.hom.naturality f)).symm
    exact (P.act_naturality f (e.hom.hom.app U a) p).trans
      (congrArg (fun b => P.act b (P.carrier.obj.map f p)) hn)
  existsUnique_act {U} p q := by
    obtain ⟨a, ha, hau⟩ := P.existsUnique_act p q
    have hhom (b : G.obj.obj U) : e.hom.hom.app U (e.inv.hom.app U b) = b :=
      congrArg (fun k => k.hom.app U b) e.inv_hom_id
    have hinv (b : F.obj.obj U) : e.inv.hom.app U (e.hom.hom.app U b) = b :=
      congrArg (fun k => k.hom.app U b) e.hom_inv_id
    refine ⟨e.inv.hom.app U a, ?_, ?_⟩
    · exact (congrArg (fun b => P.act b p) (hhom a)).trans ha
    · intro b hb
      exact (hinv b).symm.trans (congrArg (e.inv.hom.app U) (hau _ hb))
  locally_nonempty := P.locally_nonempty

end Ladic
