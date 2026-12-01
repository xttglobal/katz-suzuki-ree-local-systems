/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossMonodromyKummerAiry

/-! The normalized Kummer pullback compares the rank-one character
sheaves over the full Kummer torus. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open AlgebraicGeometry CategoryTheory Ladic Polynomial

variable {R : Type} [CommRing R] [Nontrivial R] [CharP R 2]

/-- Pullback by the affine automorphism of the integration line. -/
def scaledWittCharacterIso (ℓ : ℕ) [Fact ℓ.Prime] (a : Rˣ)
    (f g : W₂ R[X]) (phase : W₂.map (scaleIntegration a).toRingHom f = g) :
    pullbackLiftedCoefficientModule (fourthCoefficientField ℓ)
      (Spec.map (CommRingCat.ofHom (scaleIntegration a).toRingHom))
      (wittLadicSheaf ℓ f) ≅ liftCoefficientModule (wittLadicSheaf ℓ g) := by
  letI : Algebra R[X] R[X] := (scaleIntegration a).toRingHom.toAlgebra
  exact (wittLadicSheaf_pullbackIso (B := R[X]) ℓ f) ≪≫
    (coefficientModuleLiftFunctor _ (fourthCoefficientField ℓ)).mapIso
      (eqToIso (congrArg (wittLadicSheaf ℓ) phase))

variable (k : Type) [Field k] [CharP k 2] [IsAlgClosed k]

local instance laurentCharacteristicTwo : CharP (LaurentPolynomial k) 2 := by
  let c := LaurentPolynomial.C (R := k)
  have hc : Function.LeftInverse (LaurentPolynomial.eval₂ (RingHom.id k) (1 : kˣ)) c := by
    intro x
    simp [c]
  exact charP_of_injective_ringHom hc.injective 2

/-- The original and descended character sheaves become isomorphic after
the indicated Kummer pullback and the affine change of variable. Both
sheaves and the change-of-variable map are on the full Laurent base. -/
theorem normalizedKummerCharacterIso (n ℓ : ℕ) [Fact ℓ.Prime] (κ : kˣ) :
    ∃ γ : kˣ,
      let R := LaurentPolynomial k
      let c := LaurentPolynomial.C (R := k)
      let b := laurentPowerVariableUnit k
      let a := Units.map c.toMonoidHom γ * b⁻¹ ^ h n
      let z := (Units.map c.toMonoidHom κ⁻¹ * b ^ e n) ^ h n
      let f := W₂.map (phasePullback c (z : R)) (DescendedFibre.family (k := k) n)
      let g := W₂.map (phasePullback c (a : R)) (actualAiryFamilyPhase (K := k) n)
      Nonempty (pullbackLiftedCoefficientModule (fourthCoefficientField ℓ)
        (Spec.map (CommRingCat.ofHom (scaleIntegration a).toRingHom))
        (wittLadicSheaf ℓ f) ≅ liftCoefficientModule (wittLadicSheaf ℓ g)) := by
  obtain ⟨γ, phase⟩ := kummerAiry_normalizedGlobalPhase k n κ
  refine ⟨γ, ?_⟩
  exact ⟨scaledWittCharacterIso ℓ _ _ _ phase⟩

end Suzuki.GrossMonodromy
