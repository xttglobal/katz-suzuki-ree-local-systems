/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymRamificationModel
import ReeCohomologySinglePuncture
import ReeCohomologyProperComparison
import Ladic.EllAdicHOneAutomorphism
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! The integral Betti–genus theorem for arbitrary projective curves,
combined with the computed genus and the boundary section, gives the
compact cohomology of every one-pole Artin–Schreier cubic. For
prime-to-characteristic torsion coefficients see Stacks Project, Lemma
59.69.1 (tag 03RN), followed by the integral inverse limit. -/
noncomputable section
namespace Ree.DefiningField.PrymModel
open AlgebraicGeometry CategoryTheory Polynomial Ladic InfinityChart Module
open Katz.FiniteCoefficients Katz.FiniteBoundary Katz.GaussChartSpecialization
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
attribute [local irreducible] largeCoefficientGlobalCohomology

/-- Integral first cohomology of a smooth proper connected geometric
curve is free of rank twice its coherent genus. The curve is the normal
projective model of an arbitrary finite separable extension. -/
def IntegralCurveBettiGenus (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ (k L : Type) [Field k] [CharP k 3] [IsAlgClosed k] [NeZero (ℓ : k)]
    [Field L] [Algebra (RatFunc k) L] [FiniteDimensional (RatFunc k) L] [Algebra.IsSeparable (RatFunc k) L],
    Nonempty (Basis (Fin (2*curveGenus (cover k L ≫ RationalBase.structureMap))) ℤ_[ℓ]
      ((compactCurve k L).EllAdicCohomology ℓ 1))

variable (ℓ : ℕ) [Fact ℓ.Prime]
  (E : Type) [NormedField E] [NormedAlgebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E]

/-- The affine-to-proper map in the main proof is the counit of
extension by zero, and its rank is computed on the same curve. -/
theorem onePoleArtinSchreierCompactHOne (models : SmoothProperCurveModelUniqueness)
    (hilbert : TotallyRamifiedDifferentFormula) (hurwitz : OneBranchRiemannHurwitz)
    (betti : IntegralCurveBettiGenus ℓ) : LaurentTower.OnePoleArtinSchreierCompactHOne ℓ E := by
  letI : CharZero E := Algebra.charZero_of_charZero ℚ_[ℓ] E
  letI : Algebra ℤ_[ℓ] E := ((algebraMap ℚ_[ℓ] E).comp (algebraMap ℤ_[ℓ] ℚ_[ℓ])).toAlgebra
  letI : IsScalarTower ℤ_[ℓ] ℚ_[ℓ] E := IsScalarTower.of_algebraMap_eq' rfl
  intro k _ _ _ _ f U P e j _ p _ _ base dense prime
  have pos : 0 < f.natDegree := by by_contra! h; exact prime (by simp [show f.natDegree = 0 by omega])
  letI := cubicFunctionFieldStructure f pos prime
  letI : Algebra.IsSeparable (RatFunc k) (prymCubicField f) :=
    (Algebra.FormallyEtale.iff_isSeparable _ _).mp inferInstance
  obtain ⟨a,_,z,section_id,complement⟩ := cubic_anyProperModel f e j p base dense prime models
  have bij := singlePoint_compactToProper_bijective E j p z section_id complement
  let forget := LinearEquiv.ofBijective (compactToProperHOne E j) bij
  let v := forget ≪≫ₗ continuousFieldUnitModuleCohomologyEquiv P E 1 ≪≫ₗ (properFieldHOneEquiv ℓ E p).symm
  obtain ⟨b⟩ := betti k (prymCubicField f)
  let c := (((b.map (ellAdicHOneIsoPullback ℓ a)).baseChange E).map v.symm)
  refine ⟨bij,Module.Finite.of_basis c,?_⟩
  rw [finrank_eq_card_basis c,Fintype.card_fin]
  exact congrArg (2*·) (cubicCurveGenus hilbert hurwitz f pos prime)

end Ree.DefiningField.PrymModel
