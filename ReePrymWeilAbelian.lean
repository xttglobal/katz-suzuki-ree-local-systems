/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymWeilFiniteIndex
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-! Abelian varieties as proper, geometrically integral, smooth group
schemes over a field. The geometric points, their arithmetic Frobenius,
and isogenies onto powers of elliptic curves are ordinary scheme data. -/
noncomputable section
namespace Ree.DefiningField.PrymModel
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Ladic Module
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

structure AbelianVarietyOver (k : Type) [Field k] where
  variety : Over (Spec (.of k))
  dimension : ℕ
  group : GrpObj variety
  proper : IsProper variety.hom
  integral : GeometricallyIntegral variety.hom
  smooth : SmoothOfRelativeDimension dimension variety.hom

attribute [instance] AbelianVarietyOver.group AbelianVarietyOver.proper AbelianVarietyOver.integral

variable {k : Type} [Field k]

instance abelianVarietyOverComm (A : AbelianVarietyOver k) : IsCommMonObj A.variety :=
  isCommMonObj_of_isProper_of_geometricallyIntegral _

abbrev overSpecOfAlgebra (k K : Type) [Field k] [Field K] [Algebra k K] : Over (Spec (.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K)))

abbrev abelianPoints (A : AbelianVarietyOver k) (K : Type) [Field K] [Algebra k K] :=
  Additive (overSpecOfAlgebra k K ⟶ A.variety)

section Finite
variable [Fintype k]
abbrev geometricAbelianPoints (A : AbelianVarietyOver k) := abelianPoints A (AlgebraicClosure k)

def arithmeticFrobeniusOver (k : Type) [Field k] [Fintype k] :
    overSpecOfAlgebra k (AlgebraicClosure k) ⟶ overSpecOfAlgebra k (AlgebraicClosure k) :=
  Over.homMk (constantsArithmeticFrobenius (k := k)) constantsArithmeticFrobenius_over

def abelianPointFrobenius (A : AbelianVarietyOver k) : geometricAbelianPoints A →+ geometricAbelianPoints A :=
  ((yonedaGrpObj A.variety).map (arithmeticFrobeniusOver k).op).hom.toAdditive

abbrev abelianTate (ℓ : ℕ) [Fact ℓ.Prime] (A : AbelianVarietyOver k) := groupRationalTate ℓ (geometricAbelianPoints A)
abbrev abelianTateFrobenius (ℓ : ℕ) [Fact ℓ.Prime] (A : AbelianVarietyOver k) := rationalTateHom ℓ (abelianPointFrobenius A)

/-- A finite, surjective homomorphism to a power of a smooth
one-dimensional proper group scheme, whose geometric 3-torsion is trivial. -/
def supersingularEllipticPowerAfter [CharP k 3] (A : AbelianVarietyOver k) (d : ℕ) [NeZero d] : Prop := by
  let K := FiniteField.Extension k 3 d
  let b := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let source := Over.mk (pullback.snd A.variety.hom b)
  letI : GrpObj (Over.mk A.variety.hom) := A.group
  letI : GrpObj source := Over.grpObjMkPullbackSnd
  exact ∃ E : AbelianVarietyOver K, E.dimension = 1 ∧
    (∀ a : abelianPoints E (AlgebraicClosure K), 3 • a = 0 → a = 0) ∧
    ∃ coords : Fin A.dimension → (source ⟶ E.variety), (∀ i, IsMonHom (coords i)) ∧
      IsFinite (Pi.lift coords).left ∧ Surjective (Pi.lift coords).left

end Finite

/-- The prime-to-characteristic Tate module of an abelian variety of
dimension g is free of rank 2g. -/
def AbelianVarietyTateRank : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] [CharP k 3] (A : AbelianVarietyOver k)
    (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ 3 →
    ∃ dim : FiniteDimensional (TateField ℓ) (abelianTate ℓ A), letI := dim
      finrank (TateField ℓ) (abelianTate ℓ A) = 2*A.dimension

/-- The implication (d2) ⇒ (d5) of Tate, Endomorphisms of Abelian
Varieties over Finite Fields, Inventiones 2 (1966), Theorem 2, over
the field of degree d. Arithmetic Frobenius there is the d-th power
of the original Frobenius. An integral scalar suffices. -/
def TateScalarIsogenyTheorem : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] [CharP k 3] (A : AbelianVarietyOver k)
    (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ 3 → ∀ (d : ℕ) [NeZero d] (c : ℤ),
    (abelianTateFrobenius ℓ A)^d = (c : TateField ℓ) • (1 : End (TateField ℓ) (abelianTate ℓ A)) →
    supersingularEllipticPowerAfter A d

end Ree.DefiningField.PrymModel
