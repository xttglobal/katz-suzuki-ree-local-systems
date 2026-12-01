/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymWeilPrymVariety
import ReePrymWeilTateSupersingular
import ReePrymWeilParameterField

/-! The Prym in the original family has dimension D and becomes
isogenous, over the stated finite extension, to the D-th power of
a supersingular elliptic curve. -/
noncomputable section
namespace Ree.DefiningField.PrymModel
open CategoryTheory AlgebraicGeometry Ladic Polynomial Module InfinityChart
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
private theorem scalar_power_of_conjugacy {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] (e : U ≃ₗ[K] V) (F : End K U) (H : End K V)
    (conj : e.conj F = H) (d : ℕ) (c : K) (power : H^d = c • (1 : End K V)) :
    F^d = c • (1 : End K U) := by
  let g := e.conjAlgEquiv K
  have eq : g F = H := conj
  apply g.injective
  rw [map_pow,eq,power,map_smul,map_one]

variable {k : Type} [Field k] [CharP k 3] [Fintype k]

abbrev cubicPrymPresentation (f : k[X]) := GeometricNormPresentation (cubicStructure f)
  (cubicStructure (f.comp (X^2))) (prymCompactCover k f) (prymCompactCover_over_constants k f)

theorem cubicPrymPresentation_exists (representable : CurvePrymRepresentability)
    (f : k[X]) (pos : 0 < f.natDegree) (prime : ¬3∣f.natDegree)
    (pos' : 0 < (f.comp (X^2)).natDegree) (prime' : ¬3∣(f.comp (X^2)).natDegree) :
    Nonempty (cubicPrymPresentation f) := by
  letI := cubicFunctionFieldStructure f pos prime
  letI := cubicFunctionFieldStructure (f.comp (X^2)) pos' prime'
  letI : Algebra.IsSeparable (RatFunc k) (prymCubicField f) := (Algebra.FormallyEtale.iff_isSeparable _ _).mp inferInstance
  letI : Algebra.IsSeparable (RatFunc k) (prymCubicField (f.comp (X^2))) := (Algebra.FormallyEtale.iff_isSeparable _ _).mp inferInstance
  have pt := cubic_has_rational_point f pos prime
  have pt' := cubic_has_rational_point (f.comp (X^2)) pos' prime'
  exact representable k (prymCubicField f) (prymCubicField (f.comp (X^2))) pt pt' (prymCompactCover k f)
    (prymCompactCover_finite k f pos prime) (prymCompactCover_dominant f pos prime pos' prime') (prymCompactCover_over_constants k f)

theorem phasePrymPresentation_exists (representable : CurvePrymRepresentability) (n : ℕ) (t : k) :
    Nonempty (cubicPrymPresentation (prymPhase n t)) := by
  have h := D_mod_three n
  apply cubicPrymPresentation_exists representable <;> simp only [prymPhase_degree,natDegree_comp,natDegree_X_pow] <;> omega

variable (n ℓ : ℕ) [Fact ℓ.Prime] [Algebra (FieldOf n) k]
local notation "M" => Monoid.exponent (ReeMatrixGroup n)
local instance : NeZero (4 * Monoid.exponent (ReeMatrixGroup n)) :=
  ⟨mul_ne_zero (by decide) Monoid.exponent_ne_zero_of_finite⟩
open Ree.RationalEquationField

theorem prymVariety_supersingular (hℓ : ℓ ≠ 3) (j : WeilField →+* TateField ℓ)
    (hilbert : TotallyRamifiedDifferentFormula) (hurwitz : OneBranchRiemannHurwitz)
    (weil : WeilRationalCurveTheorem) (representable : CurvePrymRepresentability) (comp : PicardTateWeilComparison)
    (rank : AbelianVarietyTateRank) (tate : TateScalarIsogenyTheorem)
    (arithmetic : PrymCoefficientFormula n ℓ) (m : ℕ) (card : Fintype.card k = q n^m) (t : k)
    (P : cubicPrymPresentation (prymPhase n t)) :
    P.prym.dimension = D n ∧
    supersingularEllipticPowerAfter P.prym (4*M) ∧
    (abelianTateFrobenius ℓ P.prym)^(4*M) =
      ((q n : TateField ℓ)^(2*m*M)) • (1 : End (TateField ℓ) (abelianTate ℓ P.prym)) := by
  let f := prymPhase n t
  let H := cubicRelativeFrobenius ℓ f
  let F := abelianTateFrobenius ℓ P.prym
  obtain ⟨dim,dimeq,_,scalar⟩ := prymTate_frobenius_scalar ℓ n hℓ j hilbert hurwitz weil
    (curvePicardNorm_of_representability representable) comp arithmetic m card t
  letI : FiniteDimensional (TateField ℓ) (cubicRelativeTate ℓ f) := dim
  obtain ⟨dimP,rankP⟩ := rank k P.prym ℓ hℓ
  letI : FiniteDimensional (TateField ℓ) (abelianTate ℓ P.prym) := dimP
  obtain ⟨e,conjF⟩ := prymVarietyTate_comparison (cubicStructure f) (cubicStructure (f.comp (X^2)))
    (prymCompactCover k f) (prymCompactCover_over_constants k f) P ℓ
  have same : finrank (TateField ℓ) (abelianTate ℓ P.prym) = finrank (TateField ℓ) (cubicRelativeTate ℓ f) :=
    e.finrank_eq
  have dimG : P.prym.dimension = D n := by
    rw [rankP,dimeq] at same
    omega
  have power := scalar_power_of_conjugacy e F H conjF (4*M) ((q n : TateField ℓ)^(2*m*M)) scalar
  refine ⟨dimG,?_,power⟩
  apply tate k P.prym ℓ hℓ (4*M) ((q n : ℤ)^(2*m*M))
  simpa only [Int.cast_pow,Int.cast_natCast] using power

end Ree.DefiningField.PrymModel
