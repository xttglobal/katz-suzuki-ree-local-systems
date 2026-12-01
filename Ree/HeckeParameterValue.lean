/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.CapTripleIncidence

@[expose] public noncomputable section

/-! # The uniform value of the Ree Hecke parameter -/

namespace Ree

open scoped BigOperators Classical

variable (n : ℕ) [Fintype (ReeField n)]

noncomputable local instance parameterValueWildFintype : Fintype (ThreeGroup n (ReeField n)) :=
  Fintype.ofEquiv (ReeField n × ReeField n × ReeField n) ThreeGroup.equivProd.symm

noncomputable local instance parameterValueIndexFintype : Fintype (MatrixCosetIndex n) :=
  Fintype.ofFinite _

theorem reeCapTripleCount_sum_coefficients :
    (∑ i : MatrixCosetIndex n, reeCapTripleCount n i) =
      2*(((q n : ℤ)+1)*((q n : ℤ)^2+1))+
        ((q n : ℤ)^3-1)*((q n : ℤ)^2+q n+1)+(q n : ℤ)*quadraticHeckeParameter n := by
  have ho : (∑ i : MatrixCosetIndex n, reeCapTripleCount n i) =
      reeCapTripleCount n none+∑ u : ThreeGroup n (ReeField n), reeCapTripleCount n (some u) := by
    have hi : parameterValueIndexFintype n =
        @instFintypeOption (ThreeGroup n (ReeField n)) (parameterValueWildFintype n) :=
      Subsingleton.elim _ _
    rw [hi]
    exact Fintype.sum_option _
  rw [ho,reeCapTripleCount_none]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (1 : ThreeGroup n (ReeField n))),
    reeCapTripleCount_one]
  have he : (∑ u ∈ Finset.univ.erase (1 : ThreeGroup n (ReeField n)), reeCapTripleCount n (some u)) =
      ∑ u ∈ Finset.univ.erase (1 : ThreeGroup n (ReeField n)),
        (((q n : ℤ)^2+q n+1)+(q n : ℤ)*quadraticHeckeCoefficient n u) := by
    apply Finset.sum_congr rfl
    intro u hu
    exact reeCapTripleCount_some n u (Finset.mem_erase.mp hu).1
  rw [he,Finset.sum_add_distrib,← Finset.mul_sum]
  change _+(_+(q n : ℤ)*quadraticHeckeParameter n+_) = _
  rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,
    nsmul_eq_mul,← Nat.card_eq_fintype_card,threeGroup_card]
  have hp : 1 ≤ q n^3 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (q_pos n).ne')
  rw [Nat.cast_sub hp,Nat.cast_pow,Nat.cast_one]
  ring

theorem quadraticHeckeParameter_value :
    quadraticHeckeParameter n = (q n : ℤ)-(q n : ℤ)^2 := by
  have hh := (reeCapTripleCount_sum_coefficients n).symm.trans (reeCapTripleCount_sum n)
  have hq : (q n : ℤ) ≠ 0 := by exact_mod_cast (q_pos n).ne'
  apply mul_left_cancel₀ hq
  nlinarith [hh]

end Ree
