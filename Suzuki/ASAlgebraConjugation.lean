/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.ASAlgebra

/-! The involution of the quadratic Artin–Schreier algebra sends its
generator to the generator plus one, over any characteristic-two base.
-/

namespace Suzuki

variable {A : Type*} [CommRing A] [Nontrivial A] [CharP A 2]

noncomputable def asConjugationMap (a : A) : ASAlgebra a →ₐ[A] ASAlgebra a :=
  asLift a (asGenerator a + 1) (by
    calc
      (asGenerator a + 1) ^ 2 + (asGenerator a + 1) =
          (asGenerator a ^ 2 + asGenerator a) + (1 + 1) := by rw [CharTwo.add_sq]; ring
      _ = algebraMap A (ASAlgebra a) a := by
        rw [CharTwo.add_self_eq_zero, add_zero, asGenerator_equation])

theorem asConjugationMap_generator (a : A) :
    asConjugationMap a (asGenerator a) = asGenerator a + 1 := asLift_generator _ _ _

theorem asConjugationMap_square (a : A) :
    (asConjugationMap a).comp (asConjugationMap a) = AlgHom.id A (ASAlgebra a) := by
  apply asAlgebra_hom_ext a
  change asConjugationMap a (asConjugationMap a (asGenerator a)) = asGenerator a
  rw [asConjugationMap_generator, map_add, map_one, asConjugationMap_generator,
    CharTwo.add_cancel_right]

noncomputable def asConjugation (a : A) : ASAlgebra a ≃ₐ[A] ASAlgebra a :=
  AlgEquiv.ofAlgHom (asConjugationMap a) (asConjugationMap a)
    (asConjugationMap_square a) (asConjugationMap_square a)

theorem asConjugation_generator (a : A) :
    asConjugation a (asGenerator a) = asGenerator a + 1 := asConjugationMap_generator a

theorem asConjugation_apply_twice (a : A) (x : ASAlgebra a) :
    asConjugation a (asConjugation a x) = x :=
  DFunLike.congr_fun (asConjugationMap_square a) x

theorem asConjugation_generator_ne (a : A) :
    asConjugation a (asGenerator a) ≠ asGenerator a := by
  rw [asConjugation_generator, ne_eq, add_eq_left]
  exact one_ne_zero

end Suzuki
