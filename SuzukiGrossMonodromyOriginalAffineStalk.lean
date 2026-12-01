/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossMonodromyLisse
import SuzukiGrossMonodromyCoefficients
import SuzukiFourierCoverInclusion
import SuzukiGrossMonodromyKummerAffine
import SuzukiGrossMonodromyPhysicalRigidity

/-! The affine original Airy monodromy, before and after scalar
extension to the algebraic closure of the coefficient field. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open AlgebraicGeometry CategoryTheory Ladic
set_option autoImplicit false

variable {k : Type} [Field k] [CharP k 2] {Ω : Type} [Field Ω] [IsAlgClosed Ω]
  (n ℓ : ℕ) [Fact ℓ.Prime] (y : Spec (.of Ω) ⟶ Spec (.of (Polynomial k)))

abbrev OriginalAffineAiryAction :=
  LisseStalkMonodromy (E := fourthCoefficientField ℓ) (𝟙 _) y y
    (Category.comp_id y) (CoverInclusion.V (actualAiryFamilyPhase (K := k) n) ℓ)

abbrev OriginalAffineAiryStalk :=
  (pointSections (fourthCoefficientField ℓ) y).obj
    (CoverInclusion.V (actualAiryFamilyPhase (K := k) n) ℓ)

/-- The original affine representation in a finite scalar-extended basis,
on the same Fourier stalk that supplies the rank. -/
def originalAffineAiryScalarAction (ρ : OriginalAffineAiryAction n ℓ y)
    (rank : Module.finrank (fourthCoefficientField ℓ) (OriginalAffineAiryStalk n ℓ y) = D n) :
    Representation (AlgebraicClosure (fourthCoefficientField ℓ))
      (FiniteEtaleFundamentalGroup y) (W n (AlgebraicClosure (fourthCoefficientField ℓ))) := by
  have hpos : 0 < Module.finrank (fourthCoefficientField ℓ) (OriginalAffineAiryStalk n ℓ y) := by
    rw [rank, D]
    exact Nat.mul_pos (h_pos n) (Nat.sub_pos_of_lt (q_gt_one n))
  letI := Module.finite_of_finrank_pos hpos
  exact suzukiScalarExtension n ρ.action rank

/-- Pull back the original Fourier action along the verified affine
scaling and relative Frobenius. -/
def originalAffinePowerPullback (γ : kˣ)
    (ρ : OriginalAffineAiryAction n ℓ (y ≫ affineKummerOriginalMap k n γ))
    (rank : Module.finrank (fourthCoefficientField ℓ)
      (OriginalAffineAiryStalk n ℓ (y ≫ affineKummerOriginalMap k n γ)) = D n) :
    Representation (AlgebraicClosure (fourthCoefficientField ℓ))
      (FiniteEtaleFundamentalGroup y) (W n (AlgebraicClosure (fourthCoefficientField ℓ))) :=
  (originalAffineAiryScalarAction n ℓ _ ρ rank).comp
    (finiteEtaleBaseChangeFundamentalGroupMap (affineKummerOriginalMap k n γ) y)

/-- Physical rigidity of this pullback follows from original affine
rigidity using the étale group isomorphism. -/
theorem originalAffinePowerPullback_rigid
    {Γ IInf C : Type*} [Group Γ] [Group IInf] [Group C]
    (d : Γ →* C) (iInf : IInf →* Γ)
    (qA : d.ker →* FiniteEtaleFundamentalGroup y)
    (γ : kˣ) (invariance : FrobeniusFactorEtaleInvariance)
    (gA : FiniteEtaleFundamentalGroup y →* G n)
    (ρ : OriginalAffineAiryAction n ℓ (y ≫ affineKummerOriginalMap k n γ))
    (rank : Module.finrank (fourthCoefficientField ℓ)
      (OriginalAffineAiryStalk n ℓ (y ≫ affineKummerOriginalMap k n γ)) = D n) :
    let φ := affineKummerFundamentalGroupEquiv k n γ y invariance
    AffinePhysicallyRigid d iInf (φ.toMonoidHom.comp qA)
      (originalAffineAiryScalarAction n ℓ _ ρ rank) (gA.comp φ.symm.toMonoidHom) →
    AffinePhysicallyRigid d iInf qA (originalAffinePowerPullback n ℓ y γ ρ rank) gA := by
  intro φ rigid
  exact affinePhysicallyRigid_of_isomorphism d iInf qA φ
    (originalAffineAiryScalarAction n ℓ _ ρ rank) gA rigid

end Suzuki.GrossMonodromy
