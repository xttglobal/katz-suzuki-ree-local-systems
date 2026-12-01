/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.ASAlgebra
import Mathlib.RingTheory.Etale.StandardEtale

/-! The quadratic Artin–Schreier algebra is étale. Its monic
presentation is identified with a standard étale presentation whose
derivative is one.
-/

namespace Suzuki

open Polynomial

variable {A : Type*} [CommRing A] [Nontrivial A] [CharP A 2]

noncomputable def asEtalePair (a : A) : StandardEtalePair A where
  f := asPolynomial a
  monic_f := asPolynomial_monic a
  g := 1
  cond := ⟨1, 0, 0, by rw [asPolynomial_derivative]; simp⟩

noncomputable def asStandardEtaleEquiv (a : A) : (asEtalePair a).Ring ≃ₐ[A] ASAlgebra a := by
  let P := asEtalePair a
  have hx : P.HasMap (asGenerator a) := by
    constructor
    · change (asPolynomial a).eval₂ (algebraMap A (ASAlgebra a)) (asGenerator a) = 0
      rw [asPolynomial_eval₂, asGenerator_equation, sub_self]
    · change IsUnit (aeval (asGenerator a) (1 : A[X]))
      simp
  let f : P.Ring →ₐ[A] ASAlgebra a := P.lift (asGenerator a) hx
  let g : ASAlgebra a →ₐ[A] P.Ring :=
    AdjoinRoot.liftAlgHom (asPolynomial a) (Algebra.ofId A P.Ring) P.X P.hasMap_X.1
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply AdjoinRoot.algHom_ext
    simp [f, g, asGenerator]
  · apply P.hom_ext
    simp [f, g, asGenerator]
    rfl

instance asAlgebra_etale (a : A) : Algebra.Etale A (ASAlgebra a) :=
  Algebra.Etale.of_equiv (asStandardEtaleEquiv a)

end Suzuki
