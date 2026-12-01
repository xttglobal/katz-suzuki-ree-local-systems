/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.ASAlgebra
import Mathlib.RingTheory.AlgebraTower

/-! Transport of a quadratic Artin–Schreier algebra along a
coefficient-algebra isomorphism. Both base and generator formulas are
proved explicitly.
-/

namespace Suzuki

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B]

noncomputable def asTransportForward (e : A ≃ₐ[R] B) (a : A) (b : B) (h : e a = b) :
    ASAlgebra a →ₐ[R] ASAlgebra b :=
  AdjoinRoot.liftAlgHom (asPolynomial a)
    ((AdjoinRoot.ofAlgHom R (asPolynomial b)).comp e.toAlgHom) (asGenerator b) (by
      rw [asPolynomial_eval₂]
      change asGenerator b ^ 2 + asGenerator b - algebraMap B (ASAlgebra b) (e a) = 0
      rw [h, asGenerator_equation, sub_self])

theorem asTransportForward_generator (e : A ≃ₐ[R] B) (a : A) (b : B) (h : e a = b) :
    asTransportForward e a b h (asGenerator a) = asGenerator b :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem asTransportForward_base (e : A ≃ₐ[R] B) (a : A) (b : B) (h : e a = b) (x : A) :
    asTransportForward e a b h (algebraMap A (ASAlgebra a) x) =
      algebraMap B (ASAlgebra b) (e x) :=
  AdjoinRoot.liftAlgHom_of _ _ _ _ _

noncomputable def asTransportEquiv (e : A ≃ₐ[R] B) (a : A) (b : B) (h : e a = b) :
    ASAlgebra a ≃ₐ[R] ASAlgebra b := by
  have hi : e.symm b = a := by rw [← h, e.symm_apply_apply]
  refine AlgEquiv.ofAlgHom (asTransportForward e a b h) (asTransportForward e.symm b a hi) ?_ ?_
  · apply AdjoinRoot.algHom_ext'
    · apply AlgHom.ext
      intro x
      change asTransportForward e a b h
        (asTransportForward e.symm b a hi (algebraMap B (ASAlgebra b) x)) = _
      rw [asTransportForward_base, asTransportForward_base, e.apply_symm_apply]
      rfl
    · change asTransportForward e a b h (asTransportForward e.symm b a hi (asGenerator b)) = _
      rw [asTransportForward_generator, asTransportForward_generator]
      rfl
  · apply AdjoinRoot.algHom_ext'
    · apply AlgHom.ext
      intro x
      change asTransportForward e.symm b a hi
        (asTransportForward e a b h (algebraMap A (ASAlgebra a) x)) = _
      rw [asTransportForward_base, asTransportForward_base, e.symm_apply_apply]
      rfl
    · change asTransportForward e.symm b a hi (asTransportForward e a b h (asGenerator a)) = _
      rw [asTransportForward_generator, asTransportForward_generator]
      rfl

theorem asTransportEquiv_generator (e : A ≃ₐ[R] B) (a : A) (b : B) (h : e a = b) :
    asTransportEquiv e a b h (asGenerator a) = asGenerator b :=
  asTransportForward_generator e a b h

theorem asTransportEquiv_base (e : A ≃ₐ[R] B) (a : A) (b : B) (h : e a = b) (x : A) :
    asTransportEquiv e a b h (algebraMap A (ASAlgebra a) x) =
      algebraMap B (ASAlgebra b) (e x) := asTransportForward_base e a b h x

end Suzuki
