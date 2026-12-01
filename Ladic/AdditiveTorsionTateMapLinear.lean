/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AdditiveTorsionTateMap
public import Ladic.AdditiveTorsionTateModule

@[expose] public noncomputable section
universe u v
namespace Ladic

def additiveTorsionTateLinearMap {A : Type u} {B : Type v}
    [AddCommGroup A] [AddCommGroup B] (f : A →+ B) (p : ℕ) [Fact p.Prime] :
    additiveTorsionTate A p →ₗ[ℤ_[p]] additiveTorsionTate B p where
  __ := additiveTorsionTateMap f p
  map_smul' a x := by
    apply Subtype.ext
    funext r
    change additiveTorsionMap f (p ^ r) ((PadicInt.toZModPow r a) • x.val r) =
      (PadicInt.toZModPow r a) • additiveTorsionMap f (p ^ r) (x.val r)
    exact ZMod.map_smul (additiveTorsionMap f (p ^ r)) (PadicInt.toZModPow r a) (x.val r)

theorem additiveTorsionTateLinearMap_toAddMonoidHom {A : Type u} {B : Type v}
    [AddCommGroup A] [AddCommGroup B] (f : A →+ B) (p : ℕ) [Fact p.Prime] :
    (additiveTorsionTateLinearMap f p).toAddMonoidHom = additiveTorsionTateMap f p := rfl

end Ladic
