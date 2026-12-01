/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.Unramified.Basic
public import Mathlib.RingTheory.Kaehler.Basic

/-! Localizing the target does not change relative differentials.
More generally the base can be enlarged through a formally unramified
map, provided both base actions on the source form a scalar tower. -/

@[expose] public noncomputable section
namespace Ladic

def kaehlerUnramifiedBaseEquiv (R S B : Type*)
    [CommRing R] [CommRing S] [CommRing B]
    [Algebra R S] [Algebra R B] [Algebra S B] [IsScalarTower R S B]
    [Algebra.FormallyUnramified R S] : Ω[B⁄R] ≃ₗ[B] Ω[B⁄S] := by
  refine LinearEquiv.ofBijective (KaehlerDifferential.map R S B B)
    ⟨?_, KaehlerDifferential.map_surjective R S B⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := (KaehlerDifferential.exact_mapBaseChange_map R S B x).mp hx
  rw [Subsingleton.elim y 0, map_zero]

end Ladic
