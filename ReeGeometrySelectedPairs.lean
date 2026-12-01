/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeGeometrySelectedInterface

/-! Restrict the same full comparison with specified residue compact
pairs and their exact affine arrows. -/
noncomputable section
namespace Ree.LaurentTower
open Ladic Polynomial AlgebraicGeometry CategoryTheory Katz.GaussChartSpecialization
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 1000
set_option Elab.async false

variable {L k : Type} [Field L] [CharP L 3] [Field k] [CharP k 3]
variable (n : ℕ) (s : L) (hs : s ≠ 0)
variable (E : Type) [Field E] [TopologicalSpace E] [IsTopologicalRing E]
local notation "j₀" => reeResidueOpen n k
local notation "j" => originalGeometryFibreOpen n s hs
local notation "A" => OriginalLocalFourierProductAlgebra n s
local notation "D" => ReeChartResidue n k

/-- Use caller-supplied residue compact pairs for the two deck maps of
the exact original compactification. The same full comparison induces
the equivalence on the selected Fourier character. -/
theorem originalReeSelected_forPairs
    {R O : ChartLabels n → Type}
    [(i : ChartLabels n) → CommRing (R i)] [(i : ChartLabels n) → CommRing (O i)]
    (models : ∀ i, ChartModelAlgebras A (R i) (O i) (D i))
    (e : CompactHOne E j₀ ≃ₗ[E] OriginalGeometryCompactHOne n s hs E)
    (natural : UniformChartHOneNaturality E models j₀ j e.toLinearMap)
    (q₀ c₀ : CompactPairAut j₀)
    (hq₀ : q₀.affine.hom = Spec.map (CommRingCat.ofHom
      ((originalReeDeckResidue n true 0).residualAction k).toRingHom))
    (hc₀ : c₀.affine.hom = Spec.map (CommRingCat.ofHom
      ((originalReeDeckResidue n false 1).residualAction k).toRingHom))
    (tq tc : ChartModelTransition models)
    (hqa : tq.ambient = originalProductQuadraticDeckEquiv n s hs)
    (hca : tc.ambient = originalProductCubicDeckEquiv n s 1)
    (hqr : tq.residual = (originalReeDeckResidue n true 0).residualAction k)
    (hcr : tc.residual = (originalReeDeckResidue n false 1).residualAction k)
    (ψ : E) :
    ∃ f : reeResidueCharacter n E ψ q₀ c₀ ≃ₗ[E] originalGeometryCharacter n s hs E ψ,
      ∀ x, (f x).val = e x.val := by
  have qnat : SmoothChartHOneNatural E e.toLinearMap q₀ (originalGeometryFibreQuadraticDeck n s hs) := by
    apply natural tq q₀ (originalGeometryFibreQuadraticDeck n s hs)
    · rw [hqr]
      exact hq₀
    · rw [hqa, originalProductQuadraticDeckEquiv_hom]
      exact originalGeometryFibreQuadraticDeck_affine n s hs
  have cnat : SmoothChartHOneNatural E e.toLinearMap c₀ (originalGeometryFibreCubicDeck n s hs 1) := by
    apply natural tc c₀ (originalGeometryFibreCubicDeck n s hs 1)
    · rw [hcr]
      exact hc₀
    · rw [hca, originalProductCubicDeckEquiv_hom]
      exact originalGeometryFibreCubicDeck_affine n s hs 1
  exact originalReeCharacterSpecialization n s hs E ψ q₀ c₀ e qnat cnat

end Ree.LaurentTower
