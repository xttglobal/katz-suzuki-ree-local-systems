/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiPointDescent
import Ladic.SuzukiActualAiryCohomology

/-! The split inclusion of a Fourier summand is equivariant at arbitrary
geometric parameters. All constructions use the same family phase. -/
noncomputable section
namespace Suzuki.CoverInclusion
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme Ladic Polynomial
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {k : Type} [Field k] [CharP k 2] {Y : Scheme}
variable (f : W₂ k[X][X]) (ℓ : ℕ) [Fact ℓ.Prime] (b : Y ⟶ Spec (.of k[X]))

abbrev integral :=
  smallRelativeCompactificationCohomologyFunctor (K := fourthCoefficientField ℓ)
    (actualAiryProjection (K := k)) actualAiryCompactification 1

abbrev action := characterCoveringAction (wittProetaleAction f) (fourthCoefficientCharacter ℓ)

abbrev C := (integral (k := k) ℓ).obj
  (coveringModule (coefficientRing _ (fourthCoefficientField ℓ)) (wittProetaleObject f))

abbrev V := (integral (k := k) ℓ).obj (wittLadicSheaf ℓ f)

abbrev atPoint := integral (k := k) ℓ ⋙ pointSections (fourthCoefficientField ℓ) b

def inclusion : (pointSections (fourthCoefficientField ℓ) b).obj (V f ℓ) →ₗ[fourthCoefficientField ℓ]
    (pointSections (fourthCoefficientField ℓ) b).obj (C f ℓ) :=
  ((atPoint ℓ b).map (invariantSheafι (action f ℓ))).hom

theorem injective : Function.Injective (inclusion f ℓ b) := by
  let D := atPoint ℓ b
  let ρ := action f ℓ
  have split : D.map (invariantSheafι ρ) ≫ D.map (SplitInvariant.invariantSheafRetraction ρ) = 𝟙 _ := by
    rw [← D.map_comp, SplitInvariant.invariantSheafι_retraction, D.map_id]
  intro x y h
  exact (ConcreteCategory.congr_hom split x).symm.trans
    ((congrArg (D.map (SplitInvariant.invariantSheafRetraction ρ)) h).trans
      (ConcreteCategory.congr_hom split y))

abbrev pointAction (g : Y ⟶ Y) (hg : g ≫ b = b) :=
  pointSectionsAction (fourthCoefficientField ℓ) b g hg

theorem natural (g : Y ⟶ Y) (hg : g ≫ b = b) :
    let P := pointSections (fourthCoefficientField ℓ) b
    let i := (integral (k := k) ℓ).map (invariantSheafι (action f ℓ))
    P.map i ≫ (pointAction ℓ b g hg).app _ = (pointAction ℓ b g hg).app _ ≫ P.map i :=
  (pointAction ℓ b g hg).naturality _

theorem apply_natural (g : Y ⟶ Y) (hg : g ≫ b = b) (x) :
    inclusion f ℓ b ((pointAction ℓ b g hg).app (V f ℓ) x) =
      (pointAction ℓ b g hg).app (C f ℓ) (inclusion f ℓ b x) :=
  (ConcreteCategory.congr_hom (natural f ℓ b g hg) x).symm

def Embeds {ι H : Type*} [AddCommGroup H] [Module (fourthCoefficientField ℓ) H]
    (g : ι → (Y ⟶ Y)) (hg : ∀ s, g s ≫ b = b)
    (T : ι → Module.End (fourthCoefficientField ℓ) H) : Prop :=
  ∃ j : (pointSections (fourthCoefficientField ℓ) b).obj (V f ℓ) →ₗ[fourthCoefficientField ℓ] H,
    Function.Injective j ∧ ∀ s x, j ((pointAction ℓ b (g s) (hg s)).app (V f ℓ) x) = T s (j x)

theorem transport {ι H : Type*} [AddCommGroup H] [Module (fourthCoefficientField ℓ) H]
    (g : ι → (Y ⟶ Y)) (hg : ∀ s, g s ≫ b = b)
    (T : ι → Module.End (fourthCoefficientField ℓ) H)
    (e : (pointSections (fourthCoefficientField ℓ) b).obj (C f ℓ) ≃ₗ[fourthCoefficientField ℓ] H)
    (he : ∀ s x, e ((pointAction ℓ b (g s) (hg s)).app (C f ℓ) x) = T s (e x)) :
    Embeds f ℓ b g hg T :=
  ⟨e.toLinearMap.comp (inclusion f ℓ b), e.injective.comp (injective f ℓ b),
    fun s x => (congrArg e (apply_natural f ℓ b (g s) (hg s) x)).trans (he s _)⟩

end Suzuki.CoverInclusion
