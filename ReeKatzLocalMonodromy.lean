/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeCompactCharacterComparison
import ReeSignedChartActions
import ReeSignedCompletedSelection
import ReeProperRationalExhaustion
import ReeSignedBorelCharacter
import ReeGaussianDeckFunctoriality
import FiniteProperCoproduct
import FiniteCompactDisjoint
import FiniteCompactActionCoordinates
import ReeCohomologyProperComparison
import ReeCohomologyProperSupportFibre
import ReeCohomologyExcisionTheorem
import ReeFourierGrossActualEndpoint

/-! Local monodromy of Katz's signed Fourier stalk at the Gross branch point. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Katz Katz.GaussChartSpecialization
open Module Ree.LaurentTower Ree.FourierGrossStalk Ree.GaussianCharacter
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000
set_option Elab.async false

variable {n : ℕ} (hn : 1 ≤ n) (std : LaurentCompletionTheory)
variable (ℓ : ℕ) [Fact ℓ.Prime]
local notation "C" => reeSignedCompletion hn std
local notation "k₀" => LaurentTower.Constants n
local notation "T" => primeCoefficientField 3 ℓ
local notation "ι" => (C).embed
local notation "sv₀" => signedChartCompleteUnit hn ι
local notation "σ" => signedCompletedInertiaLift hn std
local notation "he" => signedCompletedInertiaLift_extends hn std
local notation "d" => signedCompletedTransitionData hn std
local notation "U" => Module.End.eigenspace (gaussianGenerator (k := k₀) T) (signedCubicEigenvalue ℓ)
local notation "J" => ReeCriticalLabel n
local instance : Fintype (ReeField n) := Fintype.ofFinite _
local instance : Algebra ℤ_[ℓ] (primeCoefficientField 3 ℓ) :=
  ((algebraMap ℚ_[ℓ] (primeCoefficientField 3 ℓ)).comp (algebraMap ℤ_[ℓ] ℚ_[ℓ])).toAlgebra
local instance : IsScalarTower ℤ_[ℓ] ℚ_[ℓ] (primeCoefficientField 3 ℓ) :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- Compact-support and coefficient theorems used at the fixed coefficient
prime. These statements quantify over curves independently of the Ree family. -/
structure ReeLocalCohomologyInputs (ℓ : ℕ) [Fact ℓ.Prime] : Prop where
  nearby : SmoothNearbyCyclesComparison
  rank : OnePoleArtinSchreierCompactHOne ℓ (primeCoefficientField 3 ℓ)
  openBaseChange : Katz.CoverCharacter.ProperSupportFibreTheorem (primeCoefficientField 3 ℓ) ℓ

/-- Local hypotheses at the one completed point used by this theorem.
One may use the general compact nearby-cycle comparison, or give the
equivariant ordinary rational specialization just for this curve. -/
structure ReeLocalComparisonAt (ℓ : ℕ) [Fact ℓ.Prime] : Prop where
  nearby : SmoothNearbyCyclesComparison ∨ SignedProperRationalSpecialization hn std ℓ
  rank : OnePoleArtinSchreierCompactHOne ℓ (primeCoefficientField 3 ℓ)
  openBaseChange : Katz.CoverCharacter.ProperSupportFibreTheorem (primeCoefficientField 3 ℓ) ℓ

instance : Coe (ReeLocalCohomologyInputs ℓ) (ReeLocalComparisonAt hn std ℓ) where
  coe h := ⟨Or.inl h.nearby,h.rank,h.openBaseChange⟩

theorem reeGoodCoefficientPrime (L : Type) [Field L] [CharP L 3] (h : ℓ ≠ 3) :
    NeZero (ℓ : L) := by
  refine ⟨fun hz => ?_⟩
  have hd := (CharP.cast_eq_zero_iff L 3 ℓ).mp hz
  rcases (Nat.dvd_prime (Fact.out : ℓ.Prime)).mp hd with hunit | heq
  · omega
  · exact h heq.symm

variable [hk : NeZero (ℓ : LaurentTower.Constants n)]
variable [hc : NeZero (ℓ : (reeSignedCompletion hn std).L)]

def signedActualTransitions (S : SignedSelectedComparison hn ι ℓ k₀)
    (h : SignedCompletedNaturality hn std ℓ S) :
    SignedChartTransitions hn ι ℓ k₀ S σ he where
  data := d
  natural g a ha := by
    obtain ⟨t, ta, tr⟩ := signedCompletedChartTransition hn std g
    apply h t ((d g).compactPair (k := k₀)) a
    · rw [tr]
      exact (d g).compactPair_affine_eq k₀
    · rw [ta]
      exact ha
  origin g := (signedCompletedTransition_origin hn std g).2
  sign g := (signedCompletedTransition_origin hn std g).1
  kernel := signedCompletedTransition_kernel hn std
  center := signedCompletedTransition_central hn std

include hk hc in
theorem reeKatzLocalMonodromyOfSelection
    (M : SignedFourierStalkMonodromy hn ι ℓ)
    (S : SignedSelectedComparison hn ι ℓ k₀) (natural : SignedCompletedNaturality hn std ℓ S)
    (rank : OnePoleArtinSchreierCompactHOne ℓ T)
    (openBaseChange : Katz.CoverCharacter.ProperSupportFibreTheorem T ℓ) :
    ∃ w : Representation T (BorelGroup n) (J → U), finrank T (J → U) = q n * (q n - 1) ∧
      (∃ c v, w (borelWild n (ThreeGroup.central c)) v ≠ v) ∧
      Nonempty (Representation.Equiv ((M.global hn ι ℓ).comp (reeLaurentInertiaToGlobalFundamentalGroup n))
        (((borelQuadraticLine (E := T) n).prod w).comp (reeLaurentInertiaQuotient n))) := by
  letI := (gaussianOpen_compactRank (k := k₀) ℓ T rank).2.1
  have coeff : SmoothProperCompactCoefficientComparison ℓ T := Katz.FiniteCoefficients.smoothProperCompactCoefficientComparison ℓ T
  have cover := Katz.CoverCharacter.openCoverCharacterBaseChange ℓ T
    (Katz.CoverCharacter.finiteCoverCompactBaseChange T ℓ openBaseChange)
  exact signedFourierBorelFromTransitions hn ι ℓ k₀ S σ he
    (signedActualTransitions hn std ℓ S natural)
    (relativeProductCompactBaseChange ℓ _ cover
      (Katz.FiniteBoundary.finiteBoundaryLocalization_native ℓ _))
    (Katz.FiniteCompact.finiteCompactCoproductCoordinates _) (gaussianDeckPullback_of_coefficients (k := k₀) ℓ T rank coeff)
    (gaussianCompactReflection (k := k₀) ℓ T rank coeff) M

include hk hc in
theorem reeKatzLocalMonodromy
    (M : SignedFourierStalkMonodromy hn ι ℓ)
    (inputs : ReeLocalComparisonAt hn std ℓ) :
    ∃ w : Representation T (BorelGroup n) (J → U), finrank T (J → U) = q n * (q n - 1) ∧
      (∃ c v, w (borelWild n (ThreeGroup.central c)) v ≠ v) ∧
      Nonempty (Representation.Equiv ((M.global hn ι ℓ).comp (reeLaurentInertiaToGlobalFundamentalGroup n))
        (((borelQuadraticLine (E := T) n).prod w).comp (reeLaurentInertiaQuotient n))) := by
  obtain ⟨S, natural⟩ : ∃ S : SignedSelectedComparison hn ι ℓ k₀, SignedCompletedNaturality hn std ℓ S := by
    rcases inputs.nearby with general | rational
    · exact signedCompletedSelection hn std ℓ Katz.FiniteProperCoproduct.finiteCoproduct_proper general
        inputs.rank (Katz.FiniteCompact.finiteDisjointCompactHOne _)
    · exact signedCompletedSelectionOfProperRational hn std ℓ rational inputs.rank
  exact reeKatzLocalMonodromyOfSelection hn std ℓ M S natural inputs.rank
    inputs.openBaseChange

omit hk hc in
/-- On the Laurent absolute Galois group the Katz stalk and the finite
Gross pushout have isomorphic representations. -/
theorem reeKatzGrossInertia (hℓ : ℓ ≠ 3) (M : SignedFourierStalkMonodromy hn ι ℓ)
    (inputs : ReeLocalComparisonAt hn std ℓ) :
    Nonempty (Representation.Equiv
      ((Suzuki.GrossMonodromy.scalarExtension (AlgebraicClosure T) M.basis (M.global hn ι ℓ)).comp
        (reeLaurentInertiaToGlobalFundamentalGroup n))
      ((reeActualGlobalDegreeDLinearRepresentation (E := AlgebraicClosure T) n).comp
        (reeLaurentInertiaToGlobalFundamentalGroup n))) := by
  letI := reeGoodCoefficientPrime ℓ k₀ hℓ
  letI := reeGoodCoefficientPrime ℓ (C).L hℓ
  letI := (gaussianOpen_compactRank (k := k₀) ℓ T inputs.rank).2.1
  obtain ⟨w, rank, central, iso⟩ := reeKatzLocalMonodromy hn std ℓ M inputs
  exact ⟨signedFourierGrossLocal hn ι ℓ M w rank central iso.some⟩

end Ree.RationalEquationField
