/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.SuzukiOwnReduceRing
import Full.ComponentModel.SuzukiDeckAssembly
import Suzuki.QuadraticASDeck

/-! # The own-disc reduction clause `SuzukiOwnReduce`

For a component `z`: with `b` from `ownReduceRing_eq_deck` and
`σ = P ∘ deck_b ∘ P⁻¹` (`P = quadraticASPresentation`), `deck = leafDeck n σ` fixes the point at
infinity (`leafDeck_suzukiInfinityPt`), and the reduced own-disc chart is

`Spec D_z → P₀ → E → E → T → 𝒞₀ → 𝒞` (residue inclusion, contraction, `deck`, `ν₀`, closed-fibre
iso, inclusion), because on the affine chart each step is `Spec` of a ring map
(`residueInclusion_contraction`, `leafDeck_affine`, `Nu.affine_nu0`,
`suzukiClosedFibreIso_affineChart`) and the composite ring map is `reduce ∘ ownChi`. -/
noncomputable section
namespace Suzuki.ComponentModel.OwnReduce
open Suzuki Polynomial Ladic Katz.GaussChartSpecialization Katz.ComponentModel
  CategoryTheory CategoryTheory.Limits AlgebraicGeometry Suzuki.ComponentModel Suzuki.ChartImage
  Suzuki.ComponentModel.Assembly
open private outerResidueUnionOpen outerResidueAffineOpen outerResidueAffineIso outerResidueCurves
  outerResidueRing from SuzukiOuterResidueCompactification
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

local notation "kc" => GeometricConstants

/-- `Spec` of a four-fold composite. -/
theorem spec_map_comp4 {R₁ R₂ R₃ R₄ R₅ : Type} [CommRing R₁] [CommRing R₂] [CommRing R₃]
    [CommRing R₄] [CommRing R₅] (a : R₄ →+* R₅) (b : R₃ →+* R₄) (c : R₂ →+* R₃) (d : R₁ →+* R₂) :
    Spec.map (CommRingCat.ofHom ((a.comp b).comp (c.comp d))) =
      Spec.map (CommRingCat.ofHom a) ≫ Spec.map (CommRingCat.ofHom b) ≫
        Spec.map (CommRingCat.ofHom c) ≫ Spec.map (CommRingCat.ofHom d) := by
  simp only [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]

/-- The Witt deck of the phase is the Witt deck of `Q n (C a X)` (the phase is that, by
definition). -/
theorem wittDeck_phase (n : ℕ) [Fintype (SuzukiField n)ˣ] (z : (SuzukiField n)ˣ) (b : W₂ (ZMod 2))
    (t : OuterSpecialAlgebra n z) :
    wittDeckEquiv (Q n (C (leafConstant n z) * X)) b t =
      wittDeckEquiv (originalSuzukiConstantQuadraticPhase n z) b t := rfl

/-- The deck action on `LA` is the Witt deck conjugated by the presentation. -/
theorem deckAction_apply (n : ℕ) [Fintype (SuzukiField n)ˣ] (z : (SuzukiField n)ˣ) (b : W₂ (ZMod 2))
    (y : Nu.LA kc n) :
    quadraticASDeckAction n (leafConstant n z) (leafConstant_ne_zero n z)
        (Multiplicative.ofAdd b) y =
      leafPresentation n z (wittDeckEquiv (Q n (C (leafConstant n z) * X)) b
        ((leafPresentation n z).symm y)) := rfl

/-- The residue chart `z`, followed by the contraction onto the component `z`, is the affine
chart of the leaf through the presentation. -/
theorem residueInclusion_contraction (n : ℕ) [Fintype (SuzukiField n)ˣ] (z : (SuzukiField n)ˣ) :
    algebraicResidueInclusion (outerResidueOpen n) z ≫ suzukiContraction n z =
      Spec.map (CommRingCat.ofHom (leafPresentation n z).symm.toRingHom) ≫
        quadraticGluedAffineInclusion n := by
  classical
  have h1 : Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun z => OuterResidueAlgebra n z) z)) ≫
      (asIso (sigmaSpec (outerResidueRing n))).inv =
        Sigma.ι (fun i => Spec (outerResidueRing n i)) z := by
    rw [Iso.comp_inv_eq]
    exact (ι_sigmaSpec (outerResidueRing n) z).symm
  have h2 : Sigma.ι (outerResidueCurves n) z ≫ suzukiContraction n z = 𝟙 _ :=
    Katz.ChartModel.ι_componentContraction_self _ _ _ _ z
  change (Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun z => OuterResidueAlgebra n z) z)) ≫
      (asIso (sigmaSpec (outerResidueRing n))).inv ≫ outerResidueUnionOpen n) ≫
        suzukiContraction n z = _
  rw [← Category.assoc, h1, Category.assoc]
  unfold outerResidueUnionOpen
  rw [Sigma.ι_desc_assoc, Category.assoc, h2, Category.comp_id]
  rfl

variable (n : ℕ) (hn : 1 ≤ n) [Fintype (SuzukiField n)ˣ]
  {Ω : Type} [Field Ω] [CharP Ω 2] [Algebra (OuterChartField n) Ω]
  (w : Valuation Ω NNReal)
  (extendsValue : ∀ x, w (algebraMap (OuterChartField n) Ω x) =
    originalSuzukiSecondRealValuation n x)
  (dense : Dense {x : WithAbs (valuationRealAbsoluteValue w) |
    IsAlgebraic (OuterChartField n) x.ofAbs})

/-- The ring identity behind the clause: `reduce ∘ ownChi = P⁻¹ ∘ σ_b ∘ alpha ∘ base change`. -/
theorem ownReduceRing_eq_conj (z : (SuzukiField n)ˣ) (b : W₂ (ZMod 2))
    (hb : (wittDeckEquiv (originalSuzukiConstantQuadraticPhase n z) b).toRingHom.comp
      (ownModelRing n hn w extendsValue dense z) = ownReduceRing n hn w extendsValue dense z) :
    ownReduceRing n hn w extendsValue dense z =
      ((leafPresentation n z).symm.toRingHom.comp
        ((quadraticASDeckAction n (leafConstant n z) (leafConstant_ne_zero n z)
          (Multiplicative.ofAdd b) : Nu.LA kc n ≃ₐ[kc] Nu.LA kc n) : Nu.LA kc n →+* Nu.LA kc n)).comp
        ((leafAlpha n z).comp (ownBaseChange n hn w extendsValue dense z)) := by
  rw [← hb]
  refine RingHom.ext fun x => ?_
  calc ((wittDeckEquiv (originalSuzukiConstantQuadraticPhase n z) b).toRingHom.comp
        (ownModelRing n hn w extendsValue dense z)) x
      = wittDeckEquiv (originalSuzukiConstantQuadraticPhase n z) b ((leafPresentation n z).symm
          (leafAlpha n z (ownBaseChange n hn w extendsValue dense z x))) := rfl
    _ = wittDeckEquiv (Q n (C (leafConstant n z) * X)) b ((leafPresentation n z).symm
          (leafAlpha n z (ownBaseChange n hn w extendsValue dense z x))) := (wittDeck_phase n z b _).symm
    _ = (leafPresentation n z).symm (leafPresentation n z
          (wittDeckEquiv (Q n (C (leafConstant n z) * X)) b ((leafPresentation n z).symm
            (leafAlpha n z (ownBaseChange n hn w extendsValue dense z x))))) :=
        ((leafPresentation n z).symm_apply_apply _).symm
    _ = (leafPresentation n z).symm (quadraticASDeckAction n (leafConstant n z)
          (leafConstant_ne_zero n z) (Multiplicative.ofAdd b)
            (leafAlpha n z (ownBaseChange n hn w extendsValue dense z x))) := by
        rw [deckAction_apply]
    _ = _ := rfl

/-- **The own-disc reduction at one `Ω`.** -/
theorem suzukiOwnReduceAt : SuzukiOwnReduceAt n hn w extendsValue dense := by
  intro z
  obtain ⟨b, hb⟩ := ownReduceRing_eq_deck n hn w extendsValue dense z
  let P := leafPresentation n z
  let σ : Nu.LA kc n ≃ₐ[kc] Nu.LA kc n :=
    quadraticASDeckAction n (leafConstant n z) (leafConstant_ne_zero n z) (Multiplicative.ofAdd b)
  refine ⟨Deck.leafDeck n σ, Deck.leafDeck_suzukiInfinityPt n σ, ?_⟩
  have hnu : quadraticGluedAffineInclusion n ≫ suzukiNu0 n hn w extendsValue dense z =
      Spec.map (CommRingCat.ofHom (leafAlpha n z)) ≫
        asCoverAffineChart kc 2 (compM₀ n hn w extendsValue z) (leaf₀ n z)
          (leaf₀_degree n hn w extendsValue z (suzukiResidueEquiv n w extendsValue dense)
            (suzukiResidueEquiv_constants n hn w extendsValue dense))
          (compM₁ n hn w extendsValue z) (wittCoverG (leaf₀ n z) (leaf₁ n z))
          (wittCoverG' (compM₀ n hn w extendsValue z) (compM₁ n hn w extendsValue z)
            (leaf₀ n z) (leaf₁ n z))
          (leaf_compat n hn w extendsValue z (suzukiResidueEquiv n w extendsValue dense)
            (suzukiResidueEquiv_constants n hn w extendsValue dense)) :=
    Nu.affine_nu0 _ _ _ _ _ _ _ _ _ _ _ _ _
  have hiso : asCoverAffineChart kc 2 (compM₀ n hn w extendsValue z) (leaf₀ n z)
          (leaf₀_degree n hn w extendsValue z (suzukiResidueEquiv n w extendsValue dense)
            (suzukiResidueEquiv_constants n hn w extendsValue dense))
          (compM₁ n hn w extendsValue z) (wittCoverG (leaf₀ n z) (leaf₁ n z))
          (wittCoverG' (compM₀ n hn w extendsValue z) (compM₁ n hn w extendsValue z)
            (leaf₀ n z) (leaf₁ n z))
          (leaf_compat n hn w extendsValue z (suzukiResidueEquiv n w extendsValue dense)
            (suzukiResidueEquiv_constants n hn w extendsValue dense)) ≫
        (suzukiClosedFibreIso' n hn w extendsValue dense z).hom ≫
          closedFibreInclusion (suzukiComponentStructure n hn w extendsValue z) =
      Spec.map (CommRingCat.ofHom (ownBaseChange n hn w extendsValue dense z)) ≫
        asCoverAffineChart w.valuationSubring 2 (compM₀ n hn w extendsValue z)
          (compF₀ n hn w extendsValue z) (compF₀_degree n hn w extendsValue z)
          (compM₁ n hn w extendsValue z) (compG n hn w extendsValue z) (compG' n hn w extendsValue z)
          (comp_compat n hn w extendsValue z) :=
    suzukiClosedFibreIso_affineChart n hn w extendsValue z
      (suzukiResidueEquiv n w extendsValue dense) (suzukiResidueEquiv_constants n hn w extendsValue dense)
  have hring : Spec.map (CommRingCat.ofHom (ownReduceRing n hn w extendsValue dense z)) =
      Spec.map (CommRingCat.ofHom P.symm.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (σ : Nu.LA kc n →+* Nu.LA kc n)) ≫
          Spec.map (CommRingCat.ofHom (leafAlpha n z)) ≫
            Spec.map (CommRingCat.ofHom (ownBaseChange n hn w extendsValue dense z)) := by
    rw [ownReduceRing_eq_conj n hn w extendsValue dense z b hb]
    exact spec_map_comp4 _ _ _ _
  have hL : Spec.map (CommRingCat.ofHom (suzukiChartModels n hn w extendsValue dense z).reduce) ≫
      ownChart n hn w extendsValue dense z =
      Spec.map (CommRingCat.ofHom (ownReduceRing n hn w extendsValue dense z)) ≫
        asCoverAffineChart w.valuationSubring 2 (compM₀ n hn w extendsValue z)
          (compF₀ n hn w extendsValue z) (compF₀_degree n hn w extendsValue z)
          (compM₁ n hn w extendsValue z) (compG n hn w extendsValue z) (compG' n hn w extendsValue z)
          (comp_compat n hn w extendsValue z) := by
    rw [ownChart, ← Category.assoc, ← Spec.map_comp]
    rfl
  rw [hL, hring]
  simp only [Category.assoc]
  rw [reassoc_of% (residueInclusion_contraction n z), reassoc_of% (Deck.leafDeck_affine n σ),
    reassoc_of% hnu, hiso]

end Suzuki.ComponentModel.OwnReduce

namespace Suzuki.ComponentModel.Assembly

/-- **The own-disc reduction clause.** -/
theorem suzukiOwnReduce : SuzukiOwnReduce := by
  intro n hn _ Ω _ _ _ _ v _ _ extendsValue dense
  exact Suzuki.ComponentModel.OwnReduce.suzukiOwnReduceAt n hn v extendsValue dense

end Suzuki.ComponentModel.Assembly

#print axioms Suzuki.ComponentModel.OwnReduce.residueInclusion_contraction
#print axioms Suzuki.ComponentModel.OwnReduce.wittDeck_phase
#print axioms Suzuki.ComponentModel.OwnReduce.deckAction_apply
#print axioms Suzuki.ComponentModel.OwnReduce.ownReduceRing_eq_conj
#print axioms Suzuki.ComponentModel.OwnReduce.suzukiOwnReduceAt
#print axioms Suzuki.ComponentModel.Assembly.suzukiOwnReduce
