/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.QuadraticInfinityCyclicGroup
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Faithful characters of the cyclic infinity group exist over every
algebraically closed coefficient field of characteristic zero. The target is
the group of units of that field, via its fourth roots of unity.
-/

namespace Suzuki

theorem exists_primitive_fourth_root (L : Type*) [Field L] [CharZero L] [IsAlgClosed L] :
    ∃ ζ : L, IsPrimitiveRoot ζ 4 := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : L) (by decide : 0 < 2)
  refine ⟨ζ, IsPrimitiveRoot.iff_orderOf.mpr ?_⟩
  apply orderOf_eq_prime_pow (p := 2) (n := 1)
  · change ζ ^ 2 ≠ 1
    rw [hζ]
    norm_num
  · change ζ ^ (2 * 2) = 1
    rw [pow_mul, hζ]
    norm_num

variable {K : Type*} [Field K] [CharP K 2]

instance quadraticInfinityCyclicGroup_isCyclic (n : ℕ) :
    IsCyclic (quadraticInfinityCyclicGroup (K := K) n) :=
  Subgroup.isCyclic_zpowers _

noncomputable def quadraticInfinityCharacter (n : ℕ) (L : Type*)
    [Field L] [CharZero L] [IsAlgClosed L] : quadraticInfinityCyclicGroup (K := K) n →* Lˣ := by
  letI : HasEnoughRootsOfUnity L 4 :=
    ⟨exists_primitive_fourth_root L, rootsOfUnity.isCyclic L 4⟩
  exact (rootsOfUnity 4 L).subtype.comp
    (mulEquivOfCyclicCardEq ((quadraticInfinityCyclicGroup_card (K := K) n).trans
      (HasEnoughRootsOfUnity.natCard_rootsOfUnity L 4).symm)).toMonoidHom

theorem quadraticInfinityCharacter_injective (n : ℕ) (L : Type*)
    [Field L] [CharZero L] [IsAlgClosed L] :
    Function.Injective (quadraticInfinityCharacter (K := K) n L) := by
  dsimp only [quadraticInfinityCharacter, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe,
    MonoidHom.coe_comp, MonoidHom.coe_coe]
  exact Subtype.val_injective.comp (MulEquiv.injective _)

end Suzuki
