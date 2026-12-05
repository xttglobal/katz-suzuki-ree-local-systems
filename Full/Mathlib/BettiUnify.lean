/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymRamificationBetti
import SuzukiProperCurveBettiSource

/-!
# One integral Betti hypothesis for both endpoints

`Suzuki.ProperCurveIntegralBetti` (SuzukiProperCurveBettiSource.lean:30) and
`Ree.DefiningField.PrymModel.IntegralCurveBettiGenus` (ReePrymRamificationBetti.lean:27) state the
same theorem.

Every Ree consumer of `IntegralCurveBettiGenus` reaches it through exactly one application,
`betti k (prymCubicField f)` inside `onePoleArtinSchreierCompactHOne`
(ReePrymRamificationBetti.lean:53). Here that theorem is reproved from `ProperCurveIntegralBetti`:

* `bettiOfProper_compactCurve` : the Suzuki statement gives the Ree conclusion for the normalization
  `compactCurve k L`, for any `L`, once the curve is smooth and carries a dense affine chart finite
  and injective over `k[X]` (the hypotheses of the Suzuki statement, nothing more).
* `cubicBettiOfProper` : for the cubic Artin–Schreier fields both inputs are available inside
  `onePoleArtinSchreierCompactHOne` (smoothness by transport along the model isomorphism of
  `cubic_anyProperModel`, the chart `Spec (PrimeASAlgebra 3 f)`).
* `onePoleArtinSchreierCompactHOne_ofProper` : `onePoleArtinSchreierCompactHOne` with
  `betti : Suzuki.ProperCurveIntegralBetti ℓ` in place of `IntegralCurveBettiGenus ℓ`.

The general implication `ProperCurveIntegralBetti ℓ → IntegralCurveBettiGenus ℓ` would in addition
need that the normalization of `ℙ¹_k` in an arbitrary finite separable `L` is smooth over `k`
(a normal curve over a perfect field is smooth), which Mathlib does not have; the library never uses
`IntegralCurveBettiGenus` beyond the cubic case, so it is not needed.
-/

noncomputable section
namespace Ree.DefiningField.PrymModel
open AlgebraicGeometry CategoryTheory Polynomial Ladic InfinityChart Module
open Katz.FiniteCoefficients Katz.FiniteBoundary Katz.GaussChartSpecialization
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
attribute [local irreducible] largeCoefficientGlobalCohomology

/-- The Suzuki Betti statement applied to the normalization model, given smoothness and a chart. -/
theorem bettiOfProper_compactCurve (ℓ : ℕ) [Fact ℓ.Prime] (betti : Suzuki.ProperCurveIntegralBetti ℓ)
    (k L : Type) [Field k] [CharP k 3] [IsAlgClosed k] [NeZero (ℓ : k)]
    [Field L] [Algebra (RatFunc k) L] [FiniteDimensional (RatFunc k) L]
    [Algebra.IsSeparable (RatFunc k) L]
    [Smooth (cover k L ≫ RationalBase.structureMap)]
    {A : Type} [CommRing A] [Algebra k[X] A] [Module.Finite k[X] A]
    (j : Spec (.of A) ⟶ compactCurve k L) [IsOpenImmersion j]
    (dense : DenseRange j) (inj : Function.Injective (algebraMap k[X] A))
    (hover : j ≫ cover k L ≫ RationalBase.structureMap =
      Spec.map (CommRingCat.ofHom ((algebraMap k[X] A).comp C))) :
    Nonempty (Basis (Fin (2*curveGenus (cover k L ≫ RationalBase.structureMap))) ℤ_[ℓ]
      ((compactCurve k L).EllAdicCohomology ℓ 1)) := by
  haveI : IsProper (cover k L ≫ RationalBase.structureMap) := compactCurve_proper k L
  exact betti (cover k L ≫ RationalBase.structureMap) j dense inj hover

/-- The cubic case of `IntegralCurveBettiGenus`, from `ProperCurveIntegralBetti` and a smooth proper
model (as available in `onePoleArtinSchreierCompactHOne`). -/
theorem cubicBettiOfProper (ℓ : ℕ) [Fact ℓ.Prime] (betti : Suzuki.ProperCurveIntegralBetti ℓ)
    {k : Type} [Field k] [CharP k 3] [IsAlgClosed k] [NeZero (ℓ : k)] (f : k[X])
    (pos : 0 < f.natDegree) (prime : ¬3 ∣ f.natDegree) {U P : Scheme}
    (e : Spec (.of (PrimeASAlgebra 3 f)) ≅ U) (j : U ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ Spec (.of k)) [Smooth p] (dense : DenseRange j)
    (hbase : e.hom ≫ j ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k (PrimeASAlgebra 3 f))))
    (a : P ≅ compactCurve k (prymCubicField f)) (ha : a.hom ≫ cubicStructure f = p) :
    letI := cubicFunctionFieldStructure f pos prime
    Nonempty (Basis (Fin (2*curveGenus (cover k (prymCubicField f) ≫ RationalBase.structureMap)))
      ℤ_[ℓ] ((compactCurve k (prymCubicField f)).EllAdicCohomology ℓ 1)) := by
  letI := cubicFunctionFieldStructure f pos prime
  letI : Algebra.IsSeparable (RatFunc k) (prymCubicField f) :=
    (Algebra.FormallyEtale.iff_isSeparable _ _).mp inferInstance
  haveI : Smooth (cover k (prymCubicField f) ≫ RationalBase.structureMap) := by
    have : Smooth (a.hom ≫ cubicStructure f) := ha ▸ inferInstance
    exact (MorphismProperty.cancel_left_of_respectsIso @Smooth a.hom _).mp this
  let A := PrimeASAlgebra 3 f
  let i : Spec (.of A) ⟶ compactCurve k (prymCubicField f) := e.hom ≫ j ≫ a.hom
  have hdense : DenseRange i := by
    have h1 : DenseRange (⇑a.hom ∘ ⇑j ∘ ⇑e.hom) := by
      refine DenseRange.comp ?_ (DenseRange.comp dense ?_ j.continuous) a.hom.continuous
      · exact (Scheme.Hom.surjective a.hom).denseRange
      · exact (Scheme.Hom.surjective e.hom).denseRange
    convert h1 using 1
    funext x
    simp only [i, Scheme.Hom.comp_apply, Function.comp_apply]
    rfl
  have hinj : Function.Injective (algebraMap k[X] A) := primeASAlgebra_base_injective 3 f
  have hover : i ≫ cover k (prymCubicField f) ≫ RationalBase.structureMap =
      Spec.map (CommRingCat.ofHom ((algebraMap k[X] A).comp C)) := by
    have : ((algebraMap k[X] A).comp C) = algebraMap k A := (IsScalarTower.algebraMap_eq k k[X] A).symm
    rw [this, ← hbase, ← ha]
    simp only [i, Category.assoc]
  exact bettiOfProper_compactCurve ℓ betti k (prymCubicField f) i hdense hinj hover

/-- `onePoleArtinSchreierCompactHOne` with the Suzuki Betti statement in place of
`IntegralCurveBettiGenus`. -/
theorem onePoleArtinSchreierCompactHOne_ofProper (ℓ : ℕ) [Fact ℓ.Prime]
    (E : Type) [NormedField E] [NormedAlgebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E]
    (models : SmoothProperCurveModelUniqueness)
    (hilbert : TotallyRamifiedDifferentFormula) (hurwitz : OneBranchRiemannHurwitz)
    (betti : Suzuki.ProperCurveIntegralBetti ℓ) : LaurentTower.OnePoleArtinSchreierCompactHOne ℓ E := by
  letI : CharZero E := Algebra.charZero_of_charZero ℚ_[ℓ] E
  letI : Algebra ℤ_[ℓ] E := ((algebraMap ℚ_[ℓ] E).comp (algebraMap ℤ_[ℓ] ℚ_[ℓ])).toAlgebra
  letI : IsScalarTower ℤ_[ℓ] ℚ_[ℓ] E := IsScalarTower.of_algebraMap_eq' rfl
  intro k _ _ _ _ f U P e j _ p _ _ base dense prime
  have pos : 0 < f.natDegree := by by_contra! h; exact prime (by simp [show f.natDegree = 0 by omega])
  letI := cubicFunctionFieldStructure f pos prime
  letI : Algebra.IsSeparable (RatFunc k) (prymCubicField f) :=
    (Algebra.FormallyEtale.iff_isSeparable _ _).mp inferInstance
  obtain ⟨a,ha,z,section_id,complement⟩ := cubic_anyProperModel f e j p base dense prime models
  have bij := singlePoint_compactToProper_bijective E j p z section_id complement
  let forget := LinearEquiv.ofBijective (compactToProperHOne E j) bij
  let v := forget ≪≫ₗ continuousFieldUnitModuleCohomologyEquiv P E 1 ≪≫ₗ (properFieldHOneEquiv ℓ E p).symm
  obtain ⟨b⟩ := cubicBettiOfProper ℓ betti f pos prime e j p dense base a ha
  let c := (((b.map (ellAdicHOneIsoPullback ℓ a)).baseChange E).map v.symm)
  refine ⟨bij,Module.Finite.of_basis c,?_⟩
  rw [finrank_eq_card_basis c,Fintype.card_fin]
  exact congrArg (2*·) (cubicCurveGenus hilbert hurwitz f pos prime)

end Ree.DefiningField.PrymModel

#print axioms Ree.DefiningField.PrymModel.bettiOfProper_compactCurve
#print axioms Ree.DefiningField.PrymModel.cubicBettiOfProper
#print axioms Ree.DefiningField.PrymModel.onePoleArtinSchreierCompactHOne_ofProper
