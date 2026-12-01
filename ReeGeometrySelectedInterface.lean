/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeTransitionData
import ReeProductDeckEquivs
import ReeGeometryDeckMaps
import ReeGeometryCharacter

/-! The simultaneous Gaussian comparison on the selected Fourier compact
character. The cubic generator is the original deck (Y mapsto Y+1). -/
noncomputable section
namespace Ree.LaurentTower
def originalReeDeckResidue (n : ℕ) (quadratic : Bool) (d : ZMod 3) : ReeTransitionData n :=
  ⟨Equiv.refl _, fun _ => false, fun _ => quadratic, fun _ => if quadratic then 0 else d,
    quadratic, if quadratic then 0 else d⟩
open Ladic Polynomial AlgebraicGeometry CategoryTheory Katz.GaussChartSpecialization
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} (hn : 1 ≤ n)
variable {L k : Type} [Field L] [CharP L 3] [IsAlgClosed L] [Field k] [CharP k 3] [IsAlgClosed k]
    [Algebra (firstField n) L]
variable (v : Valuation L NNReal) [(firstCoordinateValuation n).HasExtension v]
    [v.IsNontrivial] [CompleteSpace (WithAbs (valuationRealAbsoluteValue v))]
variable (constants : k →+* L) (tower : Extension n →+* L)
variable (ht : ∀ x : firstField n, tower (x : Extension n) = algebraMap (firstField n) L x)

local notation "s" => tower (originalClusterS n)
local notation "A" => OriginalLocalFourierProductAlgebra n s
local notation "c" => geometryCentres hn tower
local notation "r" => geometryScales hn v constants tower ht

/-- Compare the joint deck character on the Gaussian reductions to the
compact Fourier character, while keeping the full comparison and its
functoriality for inertia. -/
theorem originalReeSelected_ofCharts (nonzero : s ≠ 0)
    (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : k)]
    (E : Type) [NormedField E] [NormedAlgebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E]
    (ψ : E)
    (properUnion : FiniteCoproductProper) (extend₀ : ExtendDisjointProperCurveAut k)
    (nearby : SmoothNearbyCyclesComparison)
    (rank : OnePoleArtinSchreierCompactHOne ℓ E) (union : FiniteDisjointCompactHOne E)
    (charts : SmoothConstantCharts v constants c r A (ReeChartResidue n k))
    (red : GaussSectionReduction v constants charts.constantsUnit)
    (chosen : ∀ i, ChartModelEquiv v constants (c i) (r i) A (ReeChartResidue n k i))
    (quadratic : ∃ t : ChartModelTransition
      (fun i => canonicalChartModel v constants (c i) (r i) A (ReeChartResidue n k i)
        charts.constantsUnit red (chosen i)),
      t.ambient = originalProductQuadraticDeckEquiv n s nonzero ∧
      t.residual = (originalReeDeckResidue n true 0).residualAction k)
    (cubic : ∃ t : ChartModelTransition
      (fun i => canonicalChartModel v constants (c i) (r i) A (ReeChartResidue n k i)
        charts.constantsUnit red (chosen i)),
      t.ambient = originalProductCubicDeckEquiv n s 1 ∧
      t.residual = (originalReeDeckResidue n false 1).residualAction k) :
    ∃ e : CompactHOne E (reeResidueOpen n k) ≃ₗ[E] OriginalGeometryCompactHOne n s nonzero E,
      ∃ q₀ c₀ : CompactPairAut (reeResidueOpen n k),
        q₀.affine.hom = Spec.map (CommRingCat.ofHom
          ((originalReeDeckResidue n true 0).residualAction k).toRingHom) ∧
        c₀.affine.hom = Spec.map (CommRingCat.ofHom
          ((originalReeDeckResidue n false 1).residualAction k).toRingHom) ∧
        UniformChartHOneNaturality E
          (fun i => canonicalChartModel v constants (c i) (r i) A (ReeChartResidue n k i)
            charts.constantsUnit red (chosen i))
          (reeResidueOpen n k) (originalGeometryFibreOpen n s nonzero) e.toLinearMap ∧
        ∃ f : reeResidueCharacter n E ψ q₀ c₀ ≃ₗ[E] originalGeometryCharacter n s nonzero E ψ,
          ∀ x, (f x).val = e x.val := by
  obtain ⟨e, natural⟩ := originalReeGeometryExhaustion hn v constants tower ht nonzero ℓ E
    properUnion nearby rank union charts red chosen
  obtain ⟨q₀, hq₀⟩ := (originalReeDeckResidue n true 0).compactPair_ofRingAction extend₀
  obtain ⟨c₀, hc₀⟩ := (originalReeDeckResidue n false 1).compactPair_ofRingAction extend₀
  obtain ⟨tq, hqa, hqr⟩ := quadratic
  obtain ⟨tc, hca, hcr⟩ := cubic
  have qnat : SmoothChartHOneNatural E e.toLinearMap q₀ (originalGeometryFibreQuadraticDeck n s nonzero) := by
    apply natural tq q₀ (originalGeometryFibreQuadraticDeck n s nonzero)
    · rw [hqr]
      exact hq₀
    · rw [hqa, originalProductQuadraticDeckEquiv_hom]
      exact originalGeometryFibreQuadraticDeck_affine n s nonzero
  have cnat : SmoothChartHOneNatural E e.toLinearMap c₀ (originalGeometryFibreCubicDeck n s nonzero 1) := by
    apply natural tc c₀ (originalGeometryFibreCubicDeck n s nonzero 1)
    · rw [hcr]
      exact hc₀
    · rw [hca, originalProductCubicDeckEquiv_hom]
      exact originalGeometryFibreCubicDeck_affine n s nonzero 1
  exact ⟨e, q₀, c₀, hq₀, hc₀, natural,
    originalReeCharacterSpecialization n s nonzero E ψ q₀ c₀ e qnat cnat⟩

end Ree.LaurentTower
