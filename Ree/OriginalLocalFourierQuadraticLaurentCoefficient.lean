/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.OriginalLocalFourierQuadraticLaurentCover
public import Ree.ReeFourierDescent
public import Ladic.PrimeASCoefficientDescent

/-! The cubic factor of the original local Fourier tensor, pulled back
through its quadratic Laurent cover, is the displayed original quadratic
curve phase. The coordinate, scalar, coefficient field, and chosen
Artin–Schreier character are all retained. -/

@[expose] public noncomputable section
namespace Ree
open Polynomial Ladic CategoryTheory AlgebraicGeometry
open scoped LaurentPolynomial
variable {K : Type} [Field K] [CharP K 3]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem originalLocalFourierQuadraticLaurentMap_toLaurent (s : Kˣ) (p : K[X]) :
    originalLocalFourierQuadraticLaurentMap s (Polynomial.toLaurent p) =
      Polynomial.toLaurent (p.comp (C (↑s⁻¹ : K) * X ^ 2)) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
      simpa only [map_add, add_comp] using congrArg₂ (· + ·) hf hg
  | monomial d a =>
      simp only [originalLocalFourierQuadraticLaurentMap, LaurentPolynomial.eval₂_toLaurent,
        Polynomial.eval₂_monomial, Polynomial.monomial_comp, map_mul, map_pow,
        Polynomial.toLaurent_C, Polynomial.toLaurent_X, Units.val_mul,
        Units.val_pow_eq_pow_val]
      rfl

theorem originalLocalFourierQuadraticLaurentPhase (n : ℕ) (s : Kˣ) :
    originalLocalFourierQuadraticLaurentMap s
      (Polynomial.toLaurent (descentPhase n (s : K))) =
        Polynomial.toLaurent (quadraticLocalCubicPhase n (s : K)) := by
  rw [originalLocalFourierQuadraticLaurentMap_toLaurent]
  simpa only [Units.val_inv_eq_inv_val] using
    congrArg Polynomial.toLaurent (descentPhase_quadratic n (s : K))

def originalLocalFourierQuadraticLaurentMorphism (s : Kˣ) :
    Spec (.of K[T;T⁻¹]) ⟶ Spec (.of K[T;T⁻¹]) :=
  Spec.map (CommRingCat.ofHom (originalLocalFourierQuadraticLaurentMap s))

variable (ℓ : ℕ) [Fact ℓ.Prime]

def originalLocalFourierQuadraticLaurentCubicSheafIso (n : ℕ) (s : Kˣ) :
    pullbackLiftedCoefficientModule (primeCoefficientField 3 ℓ)
      (originalLocalFourierQuadraticLaurentMorphism s) (localLaurentCubicSheaf ℓ n s) ≅
        liftCoefficientModule (primeASLadicSheaf 3 ℓ
          (Polynomial.toLaurent (quadraticLocalCubicPhase n (s : K)))) := by
  letI : Algebra K[T;T⁻¹] K[T;T⁻¹] := (originalLocalFourierQuadraticLaurentMap s).toAlgebra
  have e := primeASLadicSheaf_pullbackIso 3 (A := K[T;T⁻¹]) (B := K[T;T⁻¹]) ℓ
    (Polynomial.toLaurent (descentPhase n (s : K)))
  change pullbackLiftedCoefficientModule (primeCoefficientField 3 ℓ)
    (originalLocalFourierQuadraticLaurentMorphism s) (localLaurentCubicSheaf ℓ n s) ≅
      liftCoefficientModule (primeASLadicSheaf 3 ℓ
        (originalLocalFourierQuadraticLaurentMap s
          (Polynomial.toLaurent (descentPhase n (s : K))))) at e
  rw [originalLocalFourierQuadraticLaurentPhase] at e
  exact e

end Ree
