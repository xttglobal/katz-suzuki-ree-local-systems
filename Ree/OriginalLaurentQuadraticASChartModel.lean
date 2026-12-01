/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalLaurentQuadraticChartNormalization
import Ladic.ValuationQuadraticIntegralPhase
import Ladic.PrimeASBaseChange
import Ladic.PrimeASCoverCore

/- Finite étale Artin--Schreier chart over the valuation ring, with
special fibre Y³−Y=Z². This is a local model input. -/
noncomputable section
namespace Ladic
open Polynomial
open scoped TensorProduct

/-- Specialization of the AS algebra along the given polynomial
coefficient map. The ring-map identity keeps the tensor algebra fixed. -/
def polynomialPrimeASSpecialization {R K : Type*} [CommRing R] [CommRing K]
    [Algebra R[X] K[X]] (p : ℕ) (f : R →+* K) (q : R[X]) (g : K[X])
    (hf : algebraMap R[X] K[X] = Polynomial.mapRingHom f)
    (hq : q.map f = g) :
    K[X] ⊗[R[X]] PrimeASAlgebra p q ≃ₐ[K[X]] PrimeASAlgebra p g := by
  have h : algebraMap R[X] K[X] q = g := by
    rw [hf]
    exact hq
  have e := primeASBaseChangeEquiv p (B := K[X]) q
  rw [h] at e
  exact e

end Ladic
namespace Ree.LaurentTower
open Polynomial Ladic AlgebraicGeometry CategoryTheory
open scoped TensorProduct
set_option autoImplicit false
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
attribute [local instance] Polynomial.algebra

abbrev originalQuadraticChartIntegers {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :=
  (originalQuadraticChartValuation hn eta a).valuationSubring

abbrev originalQuadraticChartResidue {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :=
  IsLocalRing.ResidueField (originalQuadraticChartIntegers hn eta a)

instance originalQuadraticChartIntegers_charP {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    CharP (originalQuadraticChartIntegers hn eta a) 3 :=
  (originalQuadraticChartIntegers hn eta a).subtype.charP Subtype.val_injective 3

instance originalQuadraticChartResidue_charP {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    CharP (originalQuadraticChartResidue hn eta a) 3 :=
  CharP.of_ringHom_of_ne_zero
    (IsLocalRing.residue (originalQuadraticChartIntegers hn eta a)) 3 (by decide)

def originalQuadraticChartIntegralPhase {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) : (originalQuadraticChartIntegers hn eta a)[X] :=
  valuationQuadraticIntegralPhase (originalQuadraticChartValuation hn eta a)
    (originalQuadraticChartPhase hn eta a) (originalQuadraticChartPhase_error_coeff_small hn eta a)

theorem originalQuadraticChartIntegralPhase_generic {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    (originalQuadraticChartIntegralPhase hn eta a).map
      (originalQuadraticChartIntegers hn eta a).subtype = originalQuadraticChartPhase hn eta a :=
  valuationQuadraticIntegralPhase_generic _ _ _

theorem originalQuadraticChartIntegralPhase_special {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    (originalQuadraticChartIntegralPhase hn eta a).map
      (IsLocalRing.residue (originalQuadraticChartIntegers hn eta a)) = X ^ 2 :=
  valuationQuadraticIntegralPhase_special _ _ _

abbrev originalQuadraticASChartAlgebra {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :=
  PrimeASAlgebra 3 (originalQuadraticChartIntegralPhase hn eta a)

theorem originalQuadraticASChartAlgebra_finiteEtale {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    Algebra.Etale (originalQuadraticChartIntegers hn eta a)[X] (originalQuadraticASChartAlgebra hn eta a) ∧
      Module.Finite (originalQuadraticChartIntegers hn eta a)[X] (originalQuadraticASChartAlgebra hn eta a) ∧
      Module.Free (originalQuadraticChartIntegers hn eta a)[X] (originalQuadraticASChartAlgebra hn eta a) ∧
      Module.finrank (originalQuadraticChartIntegers hn eta a)[X] (originalQuadraticASChartAlgebra hn eta a) = 3 :=
  ⟨inferInstance, inferInstance, inferInstance, primeASAlgebra_finrank 3 _⟩

def originalQuadraticASChartScheme {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) : Scheme :=
  primeASCover 3 (originalQuadraticChartIntegralPhase hn eta a)

def originalQuadraticASChartSchemeMap {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    originalQuadraticASChartScheme hn eta a ⟶ Spec (.of (originalQuadraticChartIntegers hn eta a)[X]) :=
  primeASCoverMap 3 (originalQuadraticChartIntegralPhase hn eta a)

theorem originalQuadraticASChartScheme_finiteEtale {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    IsFinite (originalQuadraticASChartSchemeMap hn eta a) ∧
      AlgebraicGeometry.Etale (originalQuadraticASChartSchemeMap hn eta a) ∧
      Surjective (originalQuadraticASChartSchemeMap hn eta a) := by
  change IsFinite (primeASCoverMap 3 (originalQuadraticChartIntegralPhase hn eta a)) ∧
    AlgebraicGeometry.Etale (primeASCoverMap 3 (originalQuadraticChartIntegralPhase hn eta a)) ∧
    Surjective (primeASCoverMap 3 (originalQuadraticChartIntegralPhase hn eta a))
  exact ⟨primeASCover_finite 3 _, primeASCover_etale 3 _, primeASCover_surjective 3 _⟩

instance (priority := 2000) originalQuadraticChartResiduePolynomialAlgebra
    {n : ℕ} (hn : 1 ≤ n) (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    Algebra (originalQuadraticChartIntegers hn eta a)[X] (originalQuadraticChartResidue hn eta a)[X] :=
  (Polynomial.mapRingHom (IsLocalRing.residue (originalQuadraticChartIntegers hn eta a))).toAlgebra

instance (priority := 2000) originalQuadraticChartResiduePolynomialModule
    {n : ℕ} (hn : 1 ≤ n) (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    Module (originalQuadraticChartIntegers hn eta a)[X] (originalQuadraticChartResidue hn eta a)[X] :=
  @Algebra.toModule _ _ _ _ (originalQuadraticChartResiduePolynomialAlgebra hn eta a)

abbrev originalQuadraticASChartSpecialAlgebra {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :=
  (originalQuadraticChartResidue hn eta a)[X] ⊗[(originalQuadraticChartIntegers hn eta a)[X]]
    originalQuadraticASChartAlgebra hn eta a

def originalQuadraticASChartSpecialEquiv {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    originalQuadraticASChartSpecialAlgebra hn eta a ≃ₐ[(originalQuadraticChartResidue hn eta a)[X]]
      PrimeASAlgebra 3 (X ^ 2 : (originalQuadraticChartResidue hn eta a)[X]) :=
  polynomialPrimeASSpecialization
    (R := originalQuadraticChartIntegers hn eta a)
    (K := originalQuadraticChartResidue hn eta a) 3
    (IsLocalRing.residue (originalQuadraticChartIntegers hn eta a))
    (originalQuadraticChartIntegralPhase hn eta a) (X ^ 2) rfl
    (originalQuadraticChartIntegralPhase_special hn eta a)

def originalQuadraticASChartSpecialSchemeIso {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    Spec (.of (originalQuadraticASChartSpecialAlgebra hn eta a)) ≅
      primeASCover 3 (X ^ 2 : (originalQuadraticChartResidue hn eta a)[X]) :=
  Scheme.Spec.mapIso (originalQuadraticASChartSpecialEquiv hn eta a).symm.toRingEquiv.toCommRingCatIso.op

end Ree.LaurentTower
