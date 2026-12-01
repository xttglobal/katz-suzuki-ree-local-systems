/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeAlgebraicChartMaps

/-! Equivariance of both ordinary algebraic chart restrictions on the signed
Ree curve. Every model transition acts on finite cohomology, including those
whose integral automorphism need only commute with reduction. -/
noncomputable section
namespace Katz.GaussChartSpecialization
open CategoryTheory AlgebraicGeometry
set_option autoImplicit false
variable {I A : Type} [CommRing A] {T B D : I → Type}
    [(i : I) → CommRing (T i)] [(i : I) → CommRing (B i)] [(i : I) → CommRing (D i)]

def modelSectionsSplit (m : ∀ i, ChartModelAlgebras A (T i) (B i) (D i)) (s : ∀ i, D i →+* B i) : Prop :=
  ∀ i, (m i).reduce.comp (s i) = RingHom.id (D i)
open Ladic Katz.FiniteCoefficients

def commonChartNatural {U : I → Scheme.{0}} {P Q : Scheme.{0}} (g₀ : ∀ i, U i ⟶ P) (g₁ : ∀ i, U i ⟶ Q)
    (a : P ⟶ P) (b : Q ⟶ Q) (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∃ w : ∀ r, schemeChartLevel U ℓ r →+ schemeChartLevel U ℓ r,
    (∀ r x, schemeChartRestriction g₀ ℓ r (ellAdicFiniteCohomologyPullback a ℓ r 1 x) =
      w r (schemeChartRestriction g₀ ℓ r x)) ∧
    (∀ r y, schemeChartRestriction g₁ ℓ r (ellAdicFiniteCohomologyPullback b ℓ r 1 y) =
      w r (schemeChartRestriction g₁ ℓ r y))

def integralFibresDetect (m : ∀ i, ChartModelAlgebras A (T i) (B i) (D i)) (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ i r, Function.Injective (ellAdicFiniteCohomologyPullback (modelClosedFibreMap (m i)) ℓ r 1)

def compactPairChartNaturality (m : ∀ i, ChartModelAlgebras A (T i) (B i) (D i))
    (s : ∀ i, D i →+* B i) {P Q : Scheme.{0}} (j₀ : Spec (.of (∀ i, D i)) ⟶ P) (j₁ : Spec (.of A) ⟶ Q)
    (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ (t : ChartModelTransition m) (a : CompactPairAut j₀) (b : CompactPairAut j₁),
    a.affine.hom = Spec.map (CommRingCat.ofHom t.residual.toRingHom) →
    b.affine.hom = Spec.map (CommRingCat.ofHom t.ambient.toRingHom) →
    commonChartNatural (algebraicSpecialMap m s j₀) (algebraicGenericMap m j₁) a.proper.hom b.proper.hom ℓ

theorem algebraicCompactPairEquivariance (m : ∀ i, ChartModelAlgebras A (T i) (B i) (D i))
    (s : ∀ i, D i →+* B i) {P Q : Scheme.{0}}
    (j₀ : Spec (.of (∀ i, D i)) ⟶ P) (j₁ : Spec (.of A) ⟶ Q)
    (split : modelSectionsSplit m s) (ℓ : ℕ) [Fact ℓ.Prime] (detect : integralFibresDetect m ℓ) :
    compactPairChartNaturality m s j₀ j₁ ℓ := by
  intro t a b ha hb
  have sq₀ := a.square
  have sq₁ := b.square
  rw [ha] at sq₀
  rw [hb] at sq₁
  exact algebraicChartEquivariance m s j₀ j₁ t split a.proper.hom b.proper.hom sq₀ sq₁ ℓ detect

end Katz.GaussChartSpecialization

namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Katz Katz.FiniteCoefficients Katz.GaussChartSpecialization Ree.LaurentTower
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 6000
set_option maxHeartbeats 950000
set_option Elab.async false
variable {n : ℕ} (hn : 1 ≤ n) (std : LaurentCompletionTheory) (ℓ : ℕ) [Fact ℓ.Prime]
local notation "m" => signedCompletedChartModels hn std
local notation "k₀" => LaurentTower.Constants n
local notation "L₁" => (reeSignedCompletion hn std).L
local notation "v₁" => (reeSignedCompletion hn std).v
local notation "c₀" => signedCompletedConstants hn std
local notation "sv" => signedChartCompleteUnit hn (reeSignedCompletion hn std).embed
local notation "j₀" => reeResidueOpen n k₀
local notation "j₁" => originalGeometryFibreOpen n (sv : L₁) (sv).ne_zero
theorem signedAlgebraicSection_splits : modelSectionsSplit m (signedAlgebraicSection hn std) := by
  letI := signedCompletedFirstAlgebra hn std
  letI := signedCompletedFirst_hasExtension hn std
  intro i
  exact residueSection_splits (signedCompletedGaussReduction hn std)
    (originalReeChosenModels hn v₁ c₀ (signedCompletedValuedTower hn std) (signedCompletedValuedTower_firstField hn std) i)

attribute [local irreducible] modelSectionsSplit compactPairChartNaturality integralFibresDetect
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 3000000

/-- All chart transitions preserve both restrictions, by the same additive action. -/
theorem signedAlgebraicChartEquivariance (detect : integralFibresDetect m ℓ) :
    compactPairChartNaturality m (signedAlgebraicSection hn std) j₀ j₁ ℓ := by
  exact algebraicCompactPairEquivariance m (signedAlgebraicSection hn std) j₀ j₁
    (signedAlgebraicSection_splits hn std) ℓ detect

end Ree.RationalEquationField
