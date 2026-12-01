/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AdditiveTorsionTateEquiv
public import Ladic.AdditiveTorsionTateModule

/-! Tate-system additive equivalences are linear for the residue-defined p-adic actions. -/

@[expose] public noncomputable section
universe u v
namespace Ladic

variable {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]

def additiveTorsionTateLinearEquiv (e : A ≃+ B) (p : ℕ) [Fact p.Prime] :
    additiveTorsionTate A p ≃ₗ[ℤ_[p]] additiveTorsionTate B p where
  __ := additiveTorsionTateEquiv e p
  map_smul' a x := by
    apply Subtype.ext
    funext r
    change additiveTorsionEquiv e (p ^ r) ((PadicInt.toZModPow r a) • x.val r) =
      (PadicInt.toZModPow r a) • additiveTorsionEquiv e (p ^ r) (x.val r)
    exact ZMod.map_smul (additiveTorsionEquiv e (p ^ r)) (PadicInt.toZModPow r a) (x.val r)

theorem additiveTorsionTateLinearEquiv_toAddEquiv (e : A ≃+ B) (p : ℕ) [Fact p.Prime] :
    (additiveTorsionTateLinearEquiv e p).toAddEquiv = additiveTorsionTateEquiv e p := rfl

end Ladic
