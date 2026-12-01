/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymPointCount
import Ladic.PrimeASAlgebra
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-! The double cover and its rational points in the affine scheme
formalization. Coordinate changes are induced by the polynomial substitution
and keep the Artin–Schreier coordinate fixed. -/
noncomputable section
namespace Ree.DefiningField
open Polynomial Ladic AlgebraicGeometry CategoryTheory
variable {K : Type} [Field K]

private abbrev xCoord (f : K[X]) := algebraMap K[X] (PrimeASAlgebra 3 f) X
private abbrev yCoord (f : K[X]) := primeASGenerator 3 f

section Points
variable {E : Type} [Field E] [Algebra K E]

private def pointMap (f : K[X]) (p : ASPoints (fun x : E => aeval x f)) :
    PrimeASAlgebra 3 f →ₐ[K] E :=
  AdjoinRoot.liftAlgHom _ (aeval p.1) p.2.1 (by
    rw [primeASPolynomial_eval₂]
    exact sub_eq_zero.mpr p.2.2)

private theorem polynomialAtPoint (f : K[X]) (g : PrimeASAlgebra 3 f →ₐ[K] E) (p : K[X]) :
    g (algebraMap K[X] (PrimeASAlgebra 3 f) p) = aeval (g (xCoord f)) p := by
  let c := g.comp (AdjoinRoot.ofAlgHom (S := K) (primeASPolynomial 3 f))
  have eq : c = aeval (g (xCoord f)) := Polynomial.algHom_ext (by rw [aeval_X]; rfl)
  exact DFunLike.congr_fun eq p

/-- The pairs counted in the fiber formula are exactly the rational points
of the affine Artin–Schreier algebra. -/
def asExtensionPointsEquiv (f : K[X]) : ASPoints (fun x : E => aeval x f) ≃ (PrimeASAlgebra 3 f →ₐ[K] E) where
  toFun := pointMap f
  invFun g := ⟨g (xCoord f), g (yCoord f), by
    rw [← map_pow, ← map_sub, primeASGenerator_equation]
    exact polynomialAtPoint f g f⟩
  left_inv p := by
    rcases p with ⟨x, y, hy⟩
    simp [pointMap, xCoord, yCoord, primeASGenerator, AdjoinRoot.algebraMap_eq]
    exact (Subtype.heq_iff_coe_eq (fun z => by simp)).mpr rfl
  right_inv g := by
    apply AlgHom.coe_ringHom_injective
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro p
      simp only [pointMap, RingHom.comp_apply, RingHom.coe_coe,
        AdjoinRoot.liftAlgHom_of]
      exact (polynomialAtPoint f g p).symm
    · simp [pointMap, yCoord, primeASGenerator]

end Points

def asPointsEquiv (f : K[X]) : ASPoints (fun x => f.eval x) ≃ (PrimeASAlgebra 3 f →ₐ[K] K) := by
  simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using asExtensionPointsEquiv (E := K) f

/-- The contravariant homomorphism for the covering map `z=x²`. -/
def prymSquareHom (f : K[X]) : PrimeASAlgebra 3 f →ₐ[K] PrimeASAlgebra 3 (f.comp (X^2)) :=
  let F := f.comp (X^2)
  let c := (AdjoinRoot.ofAlgHom (S := K) (primeASPolynomial 3 F)).comp (aeval (X^2 : K[X]))
  AdjoinRoot.liftAlgHom _ c (yCoord F) (by
    rw [primeASPolynomial_eval₂, primeASGenerator_equation, sub_eq_zero]
    change algebraMap K[X] (PrimeASAlgebra 3 F) F = algebraMap K[X] (PrimeASAlgebra 3 F) (aeval (X^2 : K[X]) f)
    rfl)

def prymSquareMap (f : K[X]) :
    Spec (.of (PrimeASAlgebra 3 (f.comp (X^2)))) ⟶ Spec (.of (PrimeASAlgebra 3 f)) :=
  Spec.map (CommRingCat.ofHom (prymSquareHom f).toRingHom)

end Ree.DefiningField
