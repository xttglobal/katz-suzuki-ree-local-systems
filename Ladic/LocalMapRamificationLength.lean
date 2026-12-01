/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ArrowFiberLength
public import Mathlib.RingTheory.RamificationInertia.Ramification

/-! The fiber length of the induced local ring map is exactly the prime
ramification index. -/

@[expose] public noncomputable section
namespace Ladic
universe u
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

theorem localMapFiberLength_ramification (q : Ideal S) [q.IsPrime] :
    (ringMapFiberLength (Localization.localRingHom (q.under R) q
      (algebraMap R S) rfl)).toNat = q.ramificationIdx R := by
  let p := q.under R
  have hi : (IsLocalRing.maximalIdeal (Localization.AtPrime p)).map
      (Localization.localRingHom p q (algebraMap R S) rfl) =
        p.map (algebraMap R (Localization.AtPrime q)) := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p (Localization.AtPrime p),
      Ideal.map_map]
    apply congrArg (fun f : R →+* Localization.AtPrime q => p.map f)
    apply RingHom.ext
    intro x
    exact (Localization.localRingHom_to_map p q (algebraMap R S) rfl x).trans
      (IsScalarTower.algebraMap_apply R S (Localization.AtPrime q) x).symm
  unfold ringMapFiberLength
  rw [hi, Ideal.ramificationIdx_def]

end Ladic
