/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.QuadraticPhasePolynomial
public import Ree.FourierPhaseSheaf

@[expose] public section
namespace Ree
open Polynomial CategoryTheory AlgebraicGeometry Ladic
variable {K : Type} [Field K] [CharP K 3]
/-- The affine-line substitution, as a morphism of schemes. -/
noncomputable def cubicSubstitutionMorphism (r : K[X]) :
    Spec (.of K[X]) ⟶ Spec (.of K[X]) :=
  Spec.map (CommRingCat.ofHom (Polynomial.compRingHom r))

variable (ℓ : ℕ) [Fact ℓ.Prime]

noncomputable def cubicSubstitutionSheafIso (r f g : K[X]) (hfg : f.comp r = g) :
    pullbackLiftedCoefficientModule (primeCoefficientField 3 ℓ)
      (cubicSubstitutionMorphism r) (primeASLadicSheaf 3 ℓ f) ≅
        liftCoefficientModule (primeASLadicSheaf 3 ℓ g) := by
  letI : Algebra K[X] K[X] := (Polynomial.compRingHom r).toAlgebra
  have e₀ := primeASLadicSheaf_pullbackIso 3 (A := K[X]) (B := K[X]) ℓ f
  change pullbackLiftedCoefficientModule (primeCoefficientField 3 ℓ)
      (cubicSubstitutionMorphism r) (primeASLadicSheaf 3 ℓ f) ≅
        liftCoefficientModule (primeASLadicSheaf 3 ℓ (f.comp r)) at e₀
  rw [hfg] at e₀
  exact e₀

noncomputable def descendedCubicSheaf (n : ℕ) (u : K) :=
  primeASLadicSheaf 3 ℓ (descendedCubicPhase n u)

noncomputable def localCubicSheaf (n : ℕ) (s : K) :=
  primeASLadicSheaf 3 ℓ (descentPhase n s)

noncomputable def quadraticLocalCubicSheaf (n : ℕ) (s : K) :=
  primeASLadicSheaf 3 ℓ (quadraticLocalCubicPhase n s)

/-- The cubic Fourier fiber becomes the degree-e descended cubic sheaf
after the coordinate substitution x=z/t. -/
noncomputable def fourierFiberSheaf_descentIso
    (n : ℕ) (t : K) (ht : t ≠ 0) :
    pullbackLiftedCoefficientModule (primeCoefficientField 3 ℓ)
      (cubicSubstitutionMorphism (C t⁻¹ * X)) (fourierFiberSheaf ℓ n t) ≅
        liftCoefficientModule (descendedCubicSheaf ℓ n (t ^ e n)) :=
  cubicSubstitutionSheafIso ℓ _ _ _ (fourierFiberPhase_descent n t ht)

/-- The descended cubic input pulls back to the exact local-center phase
under u=s^(q*(q-1)), z=s^a*w. -/
noncomputable def descendedCubicSheaf_localIso
    (n : ℕ) (s : K) (hs : s ≠ 0) :
    pullbackLiftedCoefficientModule (primeCoefficientField 3 ℓ)
      (cubicSubstitutionMorphism (C (s ^ a n) * X))
      (descendedCubicSheaf ℓ n (s ^ (q n * (q n - 1)))) ≅
        liftCoefficientModule (localCubicSheaf ℓ n s) :=
  cubicSubstitutionSheafIso ℓ _ _ _ (descendedCubicPhase_local n s hs)

/-- The cubic factor pulled back under w=X^2/s is the sheaf of the
displayed affine curve's cubic phase. The identity also includes s=0;
the substitution is a quadratic covering only when s is nonzero. -/
noncomputable def localCubicSheaf_quadraticIso (n : ℕ) (s : K) :
    pullbackLiftedCoefficientModule (primeCoefficientField 3 ℓ)
      (cubicSubstitutionMorphism (C s⁻¹ * X ^ 2)) (localCubicSheaf ℓ n s) ≅
        liftCoefficientModule (quadraticLocalCubicSheaf ℓ n s) :=
  cubicSubstitutionSheafIso ℓ _ _ _ (descentPhase_quadratic n s)

end Ree
