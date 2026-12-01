/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.ASAlgebra

/-! An ordinary Artin–Schreier coboundary gives an explicit isomorphism
of the presented quadratic algebras.
-/

namespace Suzuki

variable {A : Type*} [CommRing A] [Nontrivial A] [CharP A 2]

noncomputable def asCoboundaryForward (a b c : A) (h : a = b + c ^ 2 + c) :
    ASAlgebra a →ₐ[A] ASAlgebra b :=
  asLift a (asGenerator b + algebraMap A (ASAlgebra b) c) (by
    calc
      _ = (asGenerator b ^ 2 + asGenerator b) +
          (algebraMap A (ASAlgebra b) c ^ 2 + algebraMap A (ASAlgebra b) c) := by
        rw [CharTwo.add_sq]
        ring
      _ = algebraMap A (ASAlgebra b) (b + c ^ 2 + c) := by
        rw [asGenerator_equation, map_add, map_add, map_pow]
        ring
      _ = algebraMap A (ASAlgebra b) a := by rw [h])

theorem asCoboundaryForward_generator (a b c : A) (h : a = b + c ^ 2 + c) :
    asCoboundaryForward a b c h (asGenerator a) =
      asGenerator b + algebraMap A (ASAlgebra b) c := asLift_generator _ _ _

omit [Nontrivial A] in
theorem asCoboundary_reverse (a b c : A) (h : a = b + c ^ 2 + c) :
    b = a + c ^ 2 + c := by
  rw [h]
  have hh : b + c ^ 2 + c + c ^ 2 + c = b + (c ^ 2 + c ^ 2) + (c + c) := by ring
  rw [hh, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero, add_zero]

noncomputable def asCoboundaryEquiv (a b c : A) (h : a = b + c ^ 2 + c) :
    ASAlgebra a ≃ₐ[A] ASAlgebra b := by
  refine AlgEquiv.ofAlgHom (asCoboundaryForward a b c h)
    (asCoboundaryForward b a c (asCoboundary_reverse a b c h)) ?_ ?_
  · apply asAlgebra_hom_ext b
    change asCoboundaryForward a b c h
      (asCoboundaryForward b a c (asCoboundary_reverse a b c h) (asGenerator b)) = asGenerator b
    rw [asCoboundaryForward_generator, map_add, AlgHom.commutes,
      asCoboundaryForward_generator, CharTwo.add_cancel_right]
  · apply asAlgebra_hom_ext a
    change asCoboundaryForward b a c (asCoboundary_reverse a b c h)
      (asCoboundaryForward a b c h (asGenerator a)) = asGenerator a
    rw [asCoboundaryForward_generator, map_add, AlgHom.commutes,
      asCoboundaryForward_generator, CharTwo.add_cancel_right]

theorem asCoboundaryEquiv_generator (a b c : A) (h : a = b + c ^ 2 + c) :
    asCoboundaryEquiv a b c h (asGenerator a) =
      asGenerator b + algebraMap A (ASAlgebra b) c := asCoboundaryForward_generator a b c h

end Suzuki
