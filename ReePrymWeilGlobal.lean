/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymWeilDescent
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! The defining-field arithmetic comparison for Katz's system gives the
supersingularity of the geometric Pryms and the exact projective count.
The finite-field point count is deduced inside the theorem. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Katz Representation Module Polynomial
open Suzuki.GrossMonodromy Ree.DefiningField Ree.DefiningField.PrymModel
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7500000
variable {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : LaurentTower.Constants n)]
local notation "T" => primeCoefficientField 3 ℓ
local notation "M" => Monoid.exponent (ReeMatrixGroup n)
local notation "Route" => finiteEtaleGeometricFiber (markedPointOne n) ≅ finiteEtaleGeometricFiber (reeOriginalKummerPoint hn)
local instance : NeZero (4 * Monoid.exponent (ReeMatrixGroup n)) := ⟨mul_ne_zero (by decide) Monoid.exponent_ne_zero_of_finite⟩
variable (std : PointedLisseFunctoriality ℓ (primeCoefficientField 3 ℓ)) (hℓ : ℓ ≠ 3)
    (valued : LaurentCompletionTheory) (cohom : ReeLocalComparisonAt hn valued ℓ) (tame : FiniteTamePowerFilling)
    (subgroup : PointedPowerCoverSubgroup) (frobInv : AffinePowerFundamentalInvariance)
    (openSurj : AffineOpenFundamentalSurjectivity) (fourier : Katz.PolynomialFourier.PolynomialFourierRankTrace)
    (ward : WardDegreeDCharacterTable) (rigidity : Katz.PolynomialFourier.QuadraticPolynomialPhysicalRigidity)
    (mark : finiteEtaleGeometricFiber (markedPointOne n) ≅ finiteEtaleGeometricFiber (reeOriginalKummerPoint hn))
    (paths : ConnectedGeometricPointPaths) (sequence : AffineGeometricFundamentalExactness)
    (hilbert : TotallyRamifiedDifferentFormula) (hurwitz : OneBranchRiemannHurwitz)
    (weil : WeilRationalCurveTheorem) (representable : CurvePrymRepresentability) (comp : PicardTateWeilComparison)
    (rank : AbelianVarietyTateRank) (tate : TateScalarIsogenyTheorem)

include hn std hℓ valued cohom tame subgroup frobInv openSurj fourier ward rigidity mark paths sequence
  hilbert hurwitz weil representable comp rank tate in
theorem katzReePrym_definingField {k : Type} [Field k] [CharP k 3] [Fintype k] [Algebra (FieldOf n) k]
    (m : ℕ) (card : Fintype.card k = q n^m) (t : k) :
    let f := prymPhase n t
    let K := FiniteField.Extension k 3 (4*M)
    Nonempty (cubicPrymPresentation f) ∧
    ((Nat.card (relativeCompactPoints k K (f.comp (X^2))) : ℂ) - Nat.card (relativeCompactPoints k K f) =
      -2*(D n : ℂ)*(q n : ℂ)^(2*m*M)) ∧
    ∀ P : cubicPrymPresentation f, P.prym.dimension = D n ∧ supersingularEllipticPowerAfter P.prym (4*M) ∧
      (abelianTateFrobenius ℓ P.prym)^(4*M) =
        ((q n : TateField ℓ)^(2*m*M)) • (1 : End (TateField ℓ) (abelianTate ℓ P.prym)) := by
  have arith : PrymCoefficientFormula n ℓ := prymCoefficientFormula hn ℓ std hℓ valued cohom tame subgroup frobInv openSurj fourier ward rigidity mark paths sequence
  letI : Algebra.IsAlgebraic ℚ WeilField := AlgebraicClosure.isAlgebraic ℚ
  let j : WeilField →ₐ[ℚ] TateField ℓ := IsAlgClosed.lift
  exact ⟨phasePrymPresentation_exists representable n t,prym_projective_point_count ℓ arith m card t,
    prymVariety_supersingular n ℓ hℓ j.toRingHom hilbert hurwitz weil representable comp rank tate arith m card t⟩

include hn std hℓ valued cohom tame subgroup frobInv openSurj fourier ward rigidity mark paths sequence
  hilbert hurwitz weil representable comp rank tate in
theorem katzReePrym_geometricParameter {Ω : Type} [Field Ω] [CharP Ω 3] [Algebra (FieldOf n) Ω]
    [Algebra.IsAlgebraic (FieldOf n) Ω] (t : Ω) :
    geometricPrymRealization n ℓ t := by
  apply geometricPrymRealization_of_finite
  intro k _ _ _ _ m card u
  obtain ⟨existsP,_,all⟩ := katzReePrym_definingField (k := k) hn ℓ std hℓ valued cohom tame subgroup frobInv openSurj
    fourier ward rigidity mark paths sequence hilbert hurwitz weil representable comp rank tate m card u
  exact ⟨existsP,all⟩

/-- The point of the parameter line defined by evaluation in a field extension.
For a transcendental parameter its defining prime is zero. -/
def prymParameterPoint (k : Type) [Field k] {Ω : Type} [Field Ω] [Algebra k Ω]
    (t : Ω) : PrimeSpectrum k[X] :=
  let ev := (aeval t : k[X] →ₐ[k] Ω).toRingHom
  ⟨RingHom.ker ev, RingHom.ker_isPrime ev⟩

/-- Evaluation at a transcendental parameter gives the generic point. -/
theorem prymParameterPoint_eq_generic_iff (k : Type) [Field k] {Ω : Type}
    [Field Ω] [Algebra k Ω] (t : Ω) :
    (prymParameterPoint k t).asIdeal = ⊥ ↔ Transcendental k t :=
  transcendental_iff_ker_eq_bot.symm

/-- The parameter T in an algebraic closure of k(T) lies over the generic point. -/
example (k : Type) [Field k] :
    (prymParameterPoint k
      (algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k)) RatFunc.X)).asIdeal = ⊥ := by
  apply (prymParameterPoint_eq_generic_iff k _).2
  exact (transcendental_algebraMap_iff (algebraMap (RatFunc k) _).injective).2
    RatFunc.transcendental_X

/-- A closed locus on the affine line containing every parameter in the
algebraic closure contains every scheme point, including the generic point. -/
private theorem closedLocus_of_algebraicClosurePoints {k : Type} [Field k]
    (Z : Set (PrimeSpectrum k[X])) (closed : IsClosed Z)
    (points : ∀ t : AlgebraicClosure k, prymParameterPoint k t ∈ Z) :
    ∀ x, x ∈ Z := by
  obtain ⟨s, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus Z).mp closed
  intro x
  apply (PrimeSpectrum.mem_zeroLocus x s).2
  intro f hf
  have vanishes : f.map (algebraMap k (AlgebraicClosure k)) = 0 := by
    apply Polynomial.funext
    intro t
    have atPoint := (PrimeSpectrum.mem_zeroLocus _ s).1 (points t) hf
    change (aeval t) f = 0 at atPoint
    simpa only [Polynomial.eval_map_algebraMap, Polynomial.eval_zero] using atPoint
  have hf0 : f = 0 :=
    (Polynomial.map_eq_zero_iff (algebraMap k (AlgebraicClosure k)).injective).1 vanishes
  exact hf0 ▸ x.asIdeal.zero_mem

include hn std hℓ valued cohom tame subgroup frobInv openSurj fourier ward rigidity mark paths sequence
  hilbert hurwitz weil representable comp rank tate in
/-- Apply the finite-field Prym theorem to the supersingular Newton locus.
The geometric inputs are Grothendieck–Katz closedness for the relative Prym
and the identification of its closed fibers with the finite-field Pryms.
The conclusion applies to evaluation in arbitrary field extensions. -/
theorem katzReePrym_closedNewtonLocus
    (Z : Set (PrimeSpectrum (FieldOf n)[X])) (closed : IsClosed Z)
    (fiber : ∀ t : AlgebraicClosure (FieldOf n), geometricPrymRealization n ℓ t →
      prymParameterPoint (FieldOf n) t ∈ Z)
    {Ω : Type} [Field Ω] [Algebra (FieldOf n) Ω] (t : Ω) :
    prymParameterPoint (FieldOf n) t ∈ Z := by
  apply closedLocus_of_algebraicClosurePoints Z closed _ (prymParameterPoint (FieldOf n) t)
  intro a
  exact fiber a (katzReePrym_geometricParameter hn ℓ std hℓ valued cohom tame subgroup frobInv
    openSurj fourier ward rigidity mark paths sequence hilbert hurwitz weil representable comp rank tate a)

end Ree.RationalEquationField
