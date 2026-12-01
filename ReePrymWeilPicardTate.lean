/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeGeometricPicardPullbackAdd
import Ladic.AdditiveTorsionTateMapLinear
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.AlgebraicGeometry.Pullbacks

/-! The relative rational Tate module of the Picard groups of a cover.
The geometric fibers, base-field Frobenius, and pullbacks on geometric
line bundles are constructed on the given schemes. Rationally the
quotient by pullback is isogenous to the connected norm kernel. -/
noncomputable section
namespace Ree.DefiningField.PrymModel
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic Module
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable (ℓ : ℕ) [Fact ℓ.Prime]
abbrev TateField := AlgebraicClosure ℚ_[ℓ]
abbrev rationalPicardTate (X : Scheme.{0}) :=
  TateField ℓ ⊗[ℤ_[ℓ]] additiveTorsionTate (NativeGeometricPicard X) ℓ

def rationalPicardPullback {X Y : Scheme.{0}} (f : X ⟶ Y) :
    rationalPicardTate ℓ Y →ₗ[TateField ℓ] rationalPicardTate ℓ X :=
  (additiveTorsionTateLinearMap (nativeGeometricPicardPullbackHom f) ℓ).baseChange (TateField ℓ)

theorem rationalPicardPullback_comp {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    rationalPicardPullback ℓ (f ≫ g) = (rationalPicardPullback ℓ f).comp (rationalPicardPullback ℓ g) := by
  unfold rationalPicardPullback
  rw [← LinearMap.baseChange_comp,nativeGeometricPicardPullbackHom_comp]
  rfl

variable {k : Type} [Field k] [Fintype k]
local notation "Ω" => AlgebraicClosure k
local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap k Ω))
variable {X Y : Scheme.{0}} (p : X ⟶ Spec (.of k)) (p' : Y ⟶ Spec (.of k))

abbrev geometricPicardCurve := pullback p b

def constantsArithmeticFrobenius : Spec (.of Ω) ⟶ Spec (.of Ω) :=
  Spec.map (CommRingCat.ofHom (FiniteField.frobeniusAlgEquivOfAlgebraic k Ω).toRingHom)

theorem constantsArithmeticFrobenius_over :
    constantsArithmeticFrobenius (k := k) ≫ b = b := by
  unfold constantsArithmeticFrobenius
  rw [← Spec.map_comp,Spec.map_inj]
  apply CommRingCat.hom_ext
  exact RingHom.ext (FiniteField.frobeniusAlgEquivOfAlgebraic k Ω).commutes

def picardCurveFrobenius : geometricPicardCurve p ⟶ geometricPicardCurve p :=
  pullback.map p b p b (𝟙 _) (constantsArithmeticFrobenius (k := k)) (𝟙 _)
    (by simp) (by simp [constantsArithmeticFrobenius_over])

def geometricPicardCover (f : Y ⟶ X) (overBase : f ≫ p = p') :
    geometricPicardCurve p' ⟶ geometricPicardCurve p :=
  pullback.map p' b p b f (𝟙 _) (𝟙 _) (by simpa using overBase.symm) (by simp)

theorem geometricPicardCover_frobenius (f : Y ⟶ X) (overBase : f ≫ p = p') :
    geometricPicardCover p p' f overBase ≫ picardCurveFrobenius p =
      picardCurveFrobenius p' ≫ geometricPicardCover p p' f overBase := by
  apply pullback.hom_ext <;> simp [geometricPicardCover,picardCurveFrobenius]

abbrev geometricPicardTate := rationalPicardTate ℓ (geometricPicardCurve p)
def geometricPicardFrobenius : End (TateField ℓ) (geometricPicardTate ℓ p) :=
  rationalPicardPullback ℓ (picardCurveFrobenius p)

variable (f : Y ⟶ X) (overBase : f ≫ p = p')
def geometricPicardPullback : geometricPicardTate ℓ p →ₗ[TateField ℓ] geometricPicardTate ℓ p' :=
  rationalPicardPullback ℓ (geometricPicardCover p p' f overBase)

theorem geometricPicardPullback_frobenius :
    (geometricPicardFrobenius ℓ p').comp (geometricPicardPullback ℓ p p' f overBase) =
    (geometricPicardPullback ℓ p p' f overBase).comp (geometricPicardFrobenius ℓ p) := by
  unfold geometricPicardFrobenius geometricPicardPullback
  rw [← rationalPicardPullback_comp,← rationalPicardPullback_comp,geometricPicardCover_frobenius]

abbrev relativePicardTate := geometricPicardTate ℓ p' ⧸ LinearMap.range (geometricPicardPullback ℓ p p' f overBase)

def relativePicardFrobenius : End (TateField ℓ) (relativePicardTate ℓ p p' f overBase) := by
  let i := geometricPicardPullback ℓ p p' f overBase
  apply i.range.mapQ i.range (geometricPicardFrobenius ℓ p')
  rintro _ ⟨a,rfl⟩
  exact ⟨_,(LinearMap.congr_fun (geometricPicardPullback_frobenius ℓ p p' f overBase) a).symm⟩

theorem relativePicardFrobenius_quotient (a : geometricPicardTate ℓ p') :
    relativePicardFrobenius ℓ p p' f overBase (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk (geometricPicardFrobenius ℓ p' a) := rfl

end Ree.DefiningField.PrymModel
