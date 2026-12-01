/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.WittPullbackIso
import Suzuki.AiryPhase
import Suzuki.WittBaseChange

/-! The two-variable Suzuki Airy phase, its AS-Witt character sheaf, and its
inverse-image fibers. No cohomological base change, stationary-phase
exhaustion, rank-D claim or normalization is inferred. -/
noncomputable section
namespace Suzuki
open Polynomial CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme Ladic
variable {K : Type} [Field K] [CharP K 2]

/-- Parameter a is the inner polynomial variable and source x the outer one. -/
def actualAiryFamilyPhase (n : ℕ) : W₂ (K[X][X]) :=
  Q n (X ^ e n) + W₂.pair 0 (C (X : K[X]) * X)

def actualAiryParameterPhase (n : ℕ) (a : K) : W₂ (K[X]) :=
  Q n (X ^ e n) + W₂.pair 0 (C a * X)

def actualAiryParameterMap (a : K) : K[X][X] →+* K[X] :=
  Polynomial.mapRingHom (aeval a).toRingHom

omit [CharP K 2] in
theorem actualAiryFamilyPhase_parameter (n : ℕ) (a : K) :
    W₂.map (actualAiryParameterMap a) (actualAiryFamilyPhase (K := K) n) =
      actualAiryParameterPhase n a := by
  simp [actualAiryFamilyPhase, actualAiryParameterPhase, actualAiryParameterMap, map_Q]

omit [CharP K 2] in
theorem actualAiryParameterPhase_point (n : ℕ) (a x : K) :
    W₂.map (aeval x).toRingHom (actualAiryParameterPhase n a) = airyPhase n a x := by
  simp [actualAiryParameterPhase, airyPhase, map_Q]

def actualAiryCharacterSheaf (n ℓ : ℕ) [Fact ℓ.Prime] :=
  wittLadicSheaf ℓ (actualAiryFamilyPhase (K := K) n)

theorem actualAiryCharacterSheaf_lisse (n ℓ : ℕ) [Fact ℓ.Prime] :
    IsLisseOfRank (actualAiryCharacterSheaf (K := K) n ℓ) 1 :=
  wittLadicSheaf_isLisse ℓ _

/-- Inverse image to a parameter fiber is the character sheaf of the
original paper's phase at that parameter. -/
def actualAiryCharacterSheaf_parameterIso (n ℓ : ℕ) [Fact ℓ.Prime] (a : K) :
    pullbackLiftedCoefficientModule (fourthCoefficientField ℓ)
      (Spec.map (CommRingCat.ofHom (actualAiryParameterMap a)))
      (actualAiryCharacterSheaf (K := K) n ℓ) ≅
    liftCoefficientModule (wittLadicSheaf ℓ (actualAiryParameterPhase n a)) := by
  letI : Algebra K[X][X] K[X] := (actualAiryParameterMap a).toAlgebra
  exact (wittLadicSheaf_pullbackIso (B := K[X]) ℓ (actualAiryFamilyPhase (K := K) n)) ≪≫
    (coefficientModuleLiftFunctor _ (fourthCoefficientField ℓ)).mapIso
      (eqToIso (congrArg (wittLadicSheaf ℓ) (actualAiryFamilyPhase_parameter n a)))

end Suzuki
