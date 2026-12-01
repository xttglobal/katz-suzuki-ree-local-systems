/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.GrossBorelFixedLocus
public import Ree.GrossGeometricInertia

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry

theorem reeBorelConjugate_fixedLocus_quotient_image (n : ℕ)
    (c : ReeMatrixGroup n) (b : BorelGroup n) (hb : b ≠ 1) :
    reeQuotientCurve n '' reeFixedLocus n (c * matrixGroupBorel n b * c⁻¹) =
      {reeQuotientCurve n (markedPoint n)} := by
  apply Set.Subset.antisymm
    (reeBorelConjugate_fixedLocus_quotient_image_subset n c b hb)
  rintro _ rfl
  refine ⟨(matrixCurveAction n c).hom (markedPoint n),
    reeFixedLocus_conjugate_mem n c (matrixGroupBorel n b) (markedPoint n)
      (markedPoint_mem_reeFixedLocus_borel n b), ?_⟩
  exact congrArg (fun k : gluedScheme n ⟶ gluedBaseScheme n => k (markedPoint n))
    (reeQuotientCurve_invariant n c)

theorem reeGeometricStabilizer_borel_conjugate_trivial (n : ℕ) {K : Type} [Field K]
    (p : Spec (.of K) ⟶ gluedScheme n)
    (hx : reeQuotientCurve n (p (IsLocalRing.closedPoint K)) ≠
      reeQuotientCurve n (markedPoint n))
    (c : ReeMatrixGroup n) (b : BorelGroup n)
    (hb : c * matrixGroupBorel n b * c⁻¹ ∈ reeGeometricStabilizer n p) : b = 1 := by
  by_contra he
  have hfixed := reeGeometricStabilizer_mem_fixedLocus n p ⟨_, hb⟩ (IsLocalRing.closedPoint K)
  have himage := reeBorelConjugate_fixedLocus_quotient_image_subset n c b he
    (Set.mem_image_of_mem (reeQuotientCurve n) hfixed)
  exact hx (Set.mem_singleton_iff.mp himage)

end Ree.RationalEquationField
