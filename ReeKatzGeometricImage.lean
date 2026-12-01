/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeFourierGrossAffineApplication
import Mathlib.RingTheory.Nullstellensatz

/-! The finite image on the original Ree stalk is already Zariski closed
after extension to an algebraically closed coefficient field. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Module Suzuki.GrossMonodromy

variable {n : ℕ} (x : Spec (.of (reeGenericClosure n)) ⟶ actualGm n)
variable (ℓ : ℕ) [Fact ℓ.Prime]
local notation "T" => primeCoefficientField 3 ℓ

/-- The point of affine matrix space defined by an endomorphism's entries. -/
def reeStalkMatrixPoint {E : Type} [Field E] (d : ℕ) (g : (End E (Fin d → E))ˣ) :
    PrimeSpectrum (MvPolynomial (Fin d × Fin d) E) :=
  MvPolynomial.pointToPoint (k := E) (fun ij =>
    LinearMap.toMatrix (Pi.basisFun E (Fin d)) (Pi.basisFun E (Fin d)) g.val ij.1 ij.2)

private theorem reeStalkMatrixPoints_closed {E : Type} [Field E] {d : ℕ}
    {S : Set (End E (Fin d → E))ˣ} (hs : S.Finite) : IsClosed (reeStalkMatrixPoint d '' S) := by
  induction S, hs using Set.Finite.induction_on with
  | empty => simp
  | @insert g s _ _ ih =>
    have h : IsClosed ({reeStalkMatrixPoint d g} : Set _) := by
      apply (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr
      change (MvPolynomial.vanishingIdeal E {_}).IsMaximal
      infer_instance
    rw [Set.image_insert_eq, ← Set.singleton_union]
    exact h.union ih

theorem reeOriginalGeometricMatrixImage
    (a : Representation T (FiniteEtaleFundamentalGroup (reeOriginalFourierPoint x))
      (ReeOriginalAffineStalk x ℓ))
    (b : Basis (Fin (D n)) T (ReeOriginalAffineStalk x ℓ))
    (image : a.asGroupHom.range ≃* ReeMatrixGroup n) :
    let H := (scalarExtension (AlgebraicClosure T) b a).toHomUnits.range
    let points := reeStalkMatrixPoint (E := AlgebraicClosure T) (D n) '' H.carrier
    closure points = points ∧ Nonempty (H ≃* ReeMatrixGroup n) := by
  let im := (scalarExtension_imageEquiv (AlgebraicClosure T) b a).symm.trans image
  letI := Finite.of_injective _ im.injective
  exact ⟨(reeStalkMatrixPoints_closed (Set.toFinite _)).closure_eq, ⟨im⟩⟩

end Ree.RationalEquationField
