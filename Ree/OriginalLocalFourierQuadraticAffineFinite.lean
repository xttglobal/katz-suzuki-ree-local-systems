/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.OriginalLocalFourierQuadraticCompactification
public import Ladic.QuadraticKummerAlgebra
public import Mathlib.RingTheory.RingHom.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! The local Fourier quadratic affine chart W=x²/s is the finite
quadratic Kummer cover, including its universal root. Finiteness is proved
from the monic quadratic presentation. -/

@[expose] public noncomputable section
namespace Ree.InfinityChart
open Polynomial Ladic CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] [CharP K 3]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def originalFourierQuadraticAffineAlgHom (s : Kˣ) : K[X] →ₐ[K] K[X] where
  __ := originalFourierQuadraticAffineRingHom s
  commutes' a := Polynomial.eval₂_C C _

theorem originalFourierQuadraticAffineRoot (s : Kˣ) :
    (quadraticKummerPolynomial (C (s : K) * X)).eval₂
      (originalFourierQuadraticAffineRingHom s) X = 0 := by
  rw [quadraticKummerPolynomial_eval₂]
  simp [originalFourierQuadraticAffineRingHom, ← mul_assoc, ← C_mul]

def originalFourierQuadraticAffineForward (s : Kˣ) :
    QuadraticKummerAlgebra (C (s : K) * X) →ₐ[K] K[X] :=
  AdjoinRoot.liftAlgHom (quadraticKummerPolynomial (C (s : K) * X))
    (originalFourierQuadraticAffineAlgHom s) X (originalFourierQuadraticAffineRoot s)

def originalFourierQuadraticAffineBackward (s : Kˣ) :
    K[X] →ₐ[K] QuadraticKummerAlgebra (C (s : K) * X) :=
  Polynomial.aeval (quadraticKummerGenerator (C (s : K) * X))

theorem originalFourierQuadraticAffineForward_root (s : Kˣ) :
    originalFourierQuadraticAffineForward s (quadraticKummerGenerator (C (s : K) * X)) =
      X := AdjoinRoot.liftAlgHom_root _ _ _ _

theorem originalFourierQuadraticAffineForward_surjective (s : Kˣ) :
    Function.Surjective (originalFourierQuadraticAffineForward s) := by
  have h : (originalFourierQuadraticAffineForward s).comp
      (originalFourierQuadraticAffineBackward s) = AlgHom.id K K[X] := by
    apply Polynomial.algHom_ext
    change originalFourierQuadraticAffineForward s
      ((Polynomial.aeval (quadraticKummerGenerator (C (s : K) * X))) X) = X
    rw [Polynomial.aeval_X]
    exact originalFourierQuadraticAffineForward_root s
  intro p
  exact ⟨originalFourierQuadraticAffineBackward s p, AlgHom.congr_fun h p⟩

theorem originalFourierQuadraticAffineRingHom_finite (s : Kˣ) :
    (originalFourierQuadraticAffineRingHom s).Finite := by
  have hf : (originalFourierQuadraticAffineForward s).toRingHom.Finite :=
    RingHom.Finite.of_surjective _ (originalFourierQuadraticAffineForward_surjective s)
  have hQ : (algebraMap K[X] (QuadraticKummerAlgebra (C (s : K) * X))).Finite :=
    RingHom.finite_algebraMap.mpr inferInstance
  have hc : (originalFourierQuadraticAffineForward s).toRingHom.comp
      (algebraMap K[X] (QuadraticKummerAlgebra (C (s : K) * X))) =
        originalFourierQuadraticAffineRingHom s := by
    apply RingHom.ext
    intro p
    exact AdjoinRoot.liftAlgHom_of (quadraticKummerPolynomial (C (s : K) * X))
      (originalFourierQuadraticAffineAlgHom s) X (originalFourierQuadraticAffineRoot s) p
  rw [← hc]
  exact hf.comp hQ

theorem originalFourierQuadraticAffineMap_finite (s : Kˣ) :
    IsFinite (originalFourierQuadraticAffineMap s) := by
  change IsFinite (Spec.map (CommRingCat.ofHom (originalFourierQuadraticAffineRingHom s)))
  rw [IsFinite.SpecMap_iff]
  exact originalFourierQuadraticAffineRingHom_finite s

end Ree.InfinityChart
