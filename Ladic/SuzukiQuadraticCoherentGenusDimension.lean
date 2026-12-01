/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.SuzukiQuadraticCechGapSpan
import Ladic.SuzukiQuadraticLaurentCoefficientBounds
import Ladic.LaurentGapCoordinates

/-! Exact dimension h of structural H¹ of the constructed Suzuki quadratic
residue curve. Upper generation and the lower projection are independent
proofs on the coordinate rings and boundary. This coherent calculation
supplies the genus input. -/
noncomputable section
namespace Suzuki
open Polynomial LaurentPolynomial Ladic
variable {K : Type} [Field K] (n : ℕ)

def quadraticLaurentGapProjection : QuadraticAffineOverlap K n →ₗ[K] (Fin (h n) → K) :=
  (laurentGapProjection K (h n)).comp
    (((quadraticLaurentBasisTwo (K := K) n).coord 1).restrictScalars K)

theorem quadraticLaurentGapProjection_affine_zero
    (x : ASAlgebra (quadraticASPolynomial (K := K) n)) :
    quadraticLaurentGapProjection (K := K) n (quadraticCoherentAffineToOverlap (K := K) n x) = 0 := by
  funext i
  change ((quadraticLaurentBasisTwo (K := K) n).repr
    (algebraMap _ (QuadraticAffineOverlap K n) x) 1).coeff (-((i.val + 1 : ℕ) : ℤ)) = 0
  rw [quadraticLaurentBasisTwo_repr_affine]
  by_contra hne
  have hh := toLaurent_mem_below K ((quadraticAffineBasisTwo (K := K) n).repr x 1)
    (Finsupp.mem_support_iff.mpr hne)
  change 0 ≤ -((i.val + 1 : ℕ) : ℤ) at hh
  omega

theorem quadraticLaurentGapProjection_infinity_zero (y : QuadraticInfinityAlgebra K n) :
    quadraticLaurentGapProjection (K := K) n (quadraticCoherentInfinityToOverlap (K := K) n y) = 0 := by
  funext i
  change ((quadraticLaurentBasisTwo (K := K) n).repr
    (quadraticCoherentInfinityToOverlap (K := K) n y) 1).coeff (-((i.val + 1 : ℕ) : ℤ)) = 0
  by_contra hne
  have hh := quadraticInfinityImage_laurentCoordinate_bound (K := K) n y
    (Finsupp.mem_support_iff.mpr hne)
  change -((i.val + 1 : ℕ) : ℤ) ≤ -((h n + 1 : ℕ) : ℤ) at hh
  have hi := i.isLt
  omega

theorem quadraticCechSubmodule_le_gapKernel :
    quadraticCechSubmodule (K := K) n ≤ (quadraticLaurentGapProjection (K := K) n).ker := by
  intro y hy
  rw [quadraticCechSubmodule_eq_rangeSum] at hy
  rcases Submodule.mem_sup.mp hy with ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
  change quadraticLaurentGapProjection (K := K) n
    (quadraticCoherentAffineToOverlapAlgHom (K := K) n a + quadraticCoherentInfinityToOverlapAlgHom (K := K) n b) = 0
  rw [map_add]
  change quadraticLaurentGapProjection (K := K) n (quadraticCoherentAffineToOverlap (K := K) n a) +
    quadraticLaurentGapProjection (K := K) n (quadraticCoherentInfinityToOverlap (K := K) n b) = 0
  rw [quadraticLaurentGapProjection_affine_zero, quadraticLaurentGapProjection_infinity_zero, add_zero]

def quadraticCechGapProjection : QuadraticCechQuotient (K := K) n →ₗ[K] (Fin (h n) → K) :=
  (quadraticCechSubmodule (K := K) n).liftQ
    (quadraticLaurentGapProjection (K := K) n) (quadraticCechSubmodule_le_gapKernel (K := K) n)

def quadraticLaurentVLinearMap : LaurentPolynomial K →ₗ[K] QuadraticAffineOverlap K n :=
  (LinearMap.toSpanSingleton (LaurentPolynomial K) (QuadraticAffineOverlap K n)
    (quadraticLaurentBasisTwo (K := K) n 1)).restrictScalars K

def quadraticCechGapSection : (Fin (h n) → K) →ₗ[K] QuadraticCechQuotient (K := K) n :=
  (quadraticCechSubmodule (K := K) n).mkQ.comp
    ((quadraticLaurentVLinearMap (K := K) n).comp (laurentGapSection K (h n)))

theorem quadraticCechGapProjection_section (f : Fin (h n) → K) :
    quadraticCechGapProjection (K := K) n (quadraticCechGapSection (K := K) n f) = f := by
  change laurentGapProjection K (h n)
    ((quadraticLaurentBasisTwo (K := K) n).repr
      ((laurentGapSection K (h n) f) • quadraticLaurentBasisTwo (K := K) n 1) 1) = f
  have hc (p : LaurentPolynomial K) :
      (quadraticLaurentBasisTwo (K := K) n).repr (p • quadraticLaurentBasisTwo (K := K) n 1) 1 = p := by
    simp
  rw [hc]
  exact laurentGapProjection_section K (h n) f

theorem quadraticCechGapProjection_surjective :
    Function.Surjective (quadraticCechGapProjection (K := K) n) :=
  fun f => ⟨quadraticCechGapSection (K := K) n f, quadraticCechGapProjection_section (K := K) n f⟩

theorem quadraticCechQuotient_finrank_eq :
    Module.finrank K (QuadraticCechQuotient (K := K) n) = h n := by
  apply Nat.le_antisymm (quadraticCechQuotient_finrank_le (K := K) n)
  have hh := LinearMap.finrank_le_finrank_of_surjective
    (quadraticCechGapProjection_surjective (K := K) n)
  simpa using hh

/-- The structural H¹ has precisely h dimensions over its canonical
original constants. No genus or cohomology rank hypothesis remains. -/
theorem quadraticCoherentHOne_finrank_eq :
    Module.finrank K (QuadraticCoherentHOne (K := K) n) = h n := by
  rw [← (quadraticCechHOneLinearEquiv (K := K) n).finrank_eq]
  exact quadraticCechQuotient_finrank_eq (K := K) n

end Suzuki
