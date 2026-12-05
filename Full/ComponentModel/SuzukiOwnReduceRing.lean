/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.SuzukiOwnReduceAlgebra
import Full.ComponentModel.SuzukiOwnReduceStatement
import Full.SuzukiEndpoint.ChartSide

/-! # Own-disc reduction: the ring computation

`D = OuterSpecialAlgebra n z = WittAlgebra φ` (`φ = Q n (a X)`), `R = compAffineRing z`.

* `ownReduceRing z = reduce ∘ ownChi z : R → D` restricts on `O[X]` to coefficientwise
  reduction (`ownReduceRing_base`);
* `ownModelRing z = P⁻¹ ∘ alpha ∘ coverABaseChange : R → D` (the ring map of
  `ν₀`-chart ≫ closed-fibre iso, `P = quadraticASPresentation`) does too (`ownModelRing_base`);
* both send `(Y₀, Y₁)` to Witt solutions of `φ` in the domain `D`, hence
  (`ownReduceRing_eq_deck`) `reduce ∘ ownChi = deck_b ∘ ownModelRing` for some `b ∈ W₂(𝔽₂)`.
-/
noncomputable section
namespace Suzuki.ComponentModel.OwnReduce
open Suzuki Polynomial Ladic Katz.GaussChartSpecialization Katz.ComponentModel
  CategoryTheory AlgebraicGeometry Suzuki.ComponentModel Suzuki.ChartImage
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

/-- Ring homs out of the two-level AS ring agree when they agree on the base and both roots. -/
theorem primeAS_two_hom_ext {B S : Type} [CommRing B] [CommRing S] {F : B} {G : PrimeASAlgebra 2 F}
    {f g : PrimeASAlgebra 2 G →+* S}
    (hB : f.comp (algebraMap B (PrimeASAlgebra 2 G)) = g.comp (algebraMap B (PrimeASAlgebra 2 G)))
    (h₀ : f (algebraMap (PrimeASAlgebra 2 F) _ (AdjoinRoot.root _)) =
      g (algebraMap (PrimeASAlgebra 2 F) _ (AdjoinRoot.root _)))
    (h₁ : f (AdjoinRoot.root _) = g (AdjoinRoot.root _)) : f = g := by
  apply AdjoinRoot.ringHom_ext _ h₁
  apply AdjoinRoot.ringHom_ext
  · have := hB
    rw [IsScalarTower.algebraMap_eq B (PrimeASAlgebra 2 F) (PrimeASAlgebra 2 G)] at this
    exact this
  · exact h₀

/-- The Witt equation of the roots of the two-level AS ring, after any ring map. -/
theorem primeAS_two_witt {O S : Type} [CommRing O] [Nontrivial O] [CommRing S] [CharP S 2]
    {F₀ F₁ : O[X]}
    (f : PrimeASAlgebra 2 (wittCoverG F₀ F₁) →+* S) :
    W₂.artinSchreier (W₂.pair (f (algebraMap (PrimeASAlgebra 2 F₀) _ (AdjoinRoot.root _)))
        (f (AdjoinRoot.root _))) =
      W₂.pair (f (algebraMap O[X] _ F₀)) (f (algebraMap O[X] _ F₁)) := by
  have h2 : (2 : S) = 0 := CharTwo.two_eq_zero
  have e0 := AdjoinRoot.eval₂_root (primeASPolynomial 2 F₀)
  rw [primeASPolynomial_eval₂] at e0
  have e1 := AdjoinRoot.eval₂_root (primeASPolynomial 2 (wittCoverG F₀ F₁))
  rw [primeASPolynomial_eval₂] at e1
  have e0' := congrArg (f.comp (algebraMap (PrimeASAlgebra 2 F₀) (PrimeASAlgebra 2 (wittCoverG F₀ F₁)))) e0
  have e1' := congrArg f e1
  simp only [map_sub, map_pow, map_zero, RingHom.comp_apply] at e0' e1'
  have hF0 : f (algebraMap (PrimeASAlgebra 2 F₀) _ (AdjoinRoot.of _ F₀)) = f (algebraMap O[X] _ F₀) := by
    rw [IsScalarTower.algebraMap_apply O[X] (PrimeASAlgebra 2 F₀) (PrimeASAlgebra 2 (wittCoverG F₀ F₁))]
    rfl
  have hF1 : f (algebraMap (PrimeASAlgebra 2 F₀) _ (algebraMap O[X] (PrimeASAlgebra 2 F₀) F₁)) =
      f (algebraMap O[X] _ F₁) := by
    rw [IsScalarTower.algebraMap_apply O[X] (PrimeASAlgebra 2 F₀) (PrimeASAlgebra 2 (wittCoverG F₀ F₁))]
  have hw : (wittCoverG F₀ F₁ : PrimeASAlgebra 2 F₀) = algebraMap O[X] _ F₁ -
      AdjoinRoot.root (primeASPolynomial 2 F₀) ^ 2 - AdjoinRoot.root (primeASPolynomial 2 F₀) ^ 3 := rfl
  have hG : f (AdjoinRoot.of _ (wittCoverG F₀ F₁)) = f (algebraMap O[X] _ F₁) -
      f (algebraMap (PrimeASAlgebra 2 F₀) _ (AdjoinRoot.root (primeASPolynomial 2 F₀))) ^ 2 -
      f (algebraMap (PrimeASAlgebra 2 F₀) _ (AdjoinRoot.root (primeASPolynomial 2 F₀))) ^ 3 := by
    change f (algebraMap (PrimeASAlgebra 2 F₀) _ (wittCoverG F₀ F₁)) = _
    refine (congrArg (fun x => f (algebraMap (PrimeASAlgebra 2 F₀)
      (PrimeASAlgebra 2 (wittCoverG F₀ F₁)) x)) hw).trans ?_
    simp only [map_sub, map_pow]
    rw [hF1]
  rw [hF0] at e0'
  rw [hG] at e1'
  rw [W₂.artinSchreier_pair]
  congr 1
  · linear_combination e0' + f (algebraMap (PrimeASAlgebra 2 F₀) _ (AdjoinRoot.root _)) * h2
  · linear_combination e1' + f (AdjoinRoot.root _) * h2

/-- **Two lifts differ by a Witt deck.** Two ring maps out of the two-level AS ring into the Witt
algebra of `φ` (a domain), both reducing the base along `π` with `π(F₀, F₁) = φ`, differ by a deck
automorphism `wittDeckEquiv φ b`. -/
theorem deck_of_lifts {Op K' : Type} [CommRing Op] [Nontrivial Op] [CommRing K'] [Nontrivial K']
    [CharP K' 2] {F₀ F₁ : Op[X]} (φ : W₂ K') [IsDomain (WittAlgebra φ)]
    [CharP (WittAlgebra φ) 2] (π : Op[X] →+* K') (hπ : W₂.pair (π F₀) (π F₁) = φ)
    (f g : PrimeASAlgebra 2 (wittCoverG F₀ F₁) →+* WittAlgebra φ)
    (hf : f.comp (algebraMap Op[X] _) = (algebraMap K' (WittAlgebra φ)).comp π)
    (hg : g.comp (algebraMap Op[X] _) = (algebraMap K' (WittAlgebra φ)).comp π) :
    ∃ b : W₂ (ZMod 2), (wittDeckEquiv φ b).toRingHom.comp g = f := by
  have hsol : ∀ h : PrimeASAlgebra 2 (wittCoverG F₀ F₁) →+* WittAlgebra φ,
      h.comp (algebraMap Op[X] _) = (algebraMap K' (WittAlgebra φ)).comp π →
      W₂.artinSchreier (W₂.pair (h (algebraMap (PrimeASAlgebra 2 F₀) _ (AdjoinRoot.root _)))
        (h (AdjoinRoot.root _))) = W₂.artinSchreier (wittUniversal φ) := by
    intro h hh
    have h0 : φ.coeff 0 = π F₀ := by rw [← hπ]; rfl
    have h1 : φ.coeff 1 = π F₁ := by rw [← hπ]; rfl
    rw [primeAS_two_witt, wittUniversal_equation]
    ext
    · change h (algebraMap Op[X] _ F₀) = algebraMap K' (WittAlgebra φ) (φ.coeff 0)
      rw [← RingHom.comp_apply h, hh, RingHom.comp_apply]
      exact congrArg (algebraMap K' (WittAlgebra φ)) h0.symm
    · change h (algebraMap Op[X] _ F₁) = algebraMap K' (WittAlgebra φ) (φ.coeff 1)
      rw [← RingHom.comp_apply h, hh, RingHom.comp_apply]
      exact congrArg (algebraMap K' (WittAlgebra φ)) h1.symm
  obtain ⟨bf, hbf⟩ := witt_solution_difference _ _ (hsol f hf)
  obtain ⟨bg, hbg⟩ := witt_solution_difference _ _ (hsol g hg)
  refine ⟨bf - bg, ?_⟩
  have key : W₂.map (wittDeckEquiv φ (bf - bg)).toRingHom
      (W₂.pair (g (algebraMap (PrimeASAlgebra 2 F₀) _ (AdjoinRoot.root _))) (g (AdjoinRoot.root _))) =
      W₂.pair (f (algebraMap (PrimeASAlgebra 2 F₀) _ (AdjoinRoot.root _))) (f (AdjoinRoot.root _)) := by
    rw [hbg, hbf, map_add, wittDeckEquiv_universal, wittConstant_natural, wittConstant_natural,
      add_assoc, ← map_add, sub_add_cancel]
  apply primeAS_two_hom_ext
  · rw [RingHom.comp_assoc, hg, hf, ← RingHom.comp_assoc]
    congr 1
    exact RingHom.ext fun x => (wittDeckEquiv φ (bf - bg)).commutes x
  · exact congrArg (fun x : W₂ (WittAlgebra φ) => x.coeff 0) key
  · exact congrArg (fun x : W₂ (WittAlgebra φ) => x.coeff 1) key

section Suzuki
variable (n : ℕ) (hn : 1 ≤ n) [Fintype (SuzukiField n)ˣ]
  {Ω : Type} [Field Ω] [CharP Ω 2] [Algebra (OuterChartField n) Ω]
  (w : Valuation Ω NNReal)
  (extendsValue : ∀ x, w (algebraMap (OuterChartField n) Ω x) =
    originalSuzukiSecondRealValuation n x)
  (dense : Dense {x : WithAbs (valuationRealAbsoluteValue w) |
    IsAlgebraic (OuterChartField n) x.ofAbs})
  (z : (SuzukiField n)ˣ)

local notation "O" => w.valuationSubring
local notation "kc" => GeometricConstants
local notation "Dz" => OuterSpecialAlgebra n z
local notation "eR" => suzukiResidueEquiv n w extendsValue dense
local notation "heR" => suzukiResidueEquiv_constants n hn w extendsValue dense

/-- The residue map `O → k` of the Suzuki endpoint. -/
abbrev resO : O →+* kc := residueMap (suzukiResidueEquiv n w extendsValue dense)

include hn in
theorem resO_small (o : O) :
    w ((o : Ω) - outerGeometricConstants n (resO n w extendsValue dense o)) < 1 := by
  have hc := RingHom.congr_fun (suzukiResidueEquiv_constants n hn w extendsValue dense)
    (resO n w extendsValue dense o)
  rw [RingHom.comp_apply, RingHom.id_apply] at hc
  have hmem : o - componentConstants n hn w extendsValue (resO n w extendsValue dense o) ∈
      IsLocalRing.maximalIdeal O := by
    rw [← IsLocalRing.residue_eq_zero_iff]
    apply (suzukiResidueEquiv n w extendsValue dense).injective
    rw [map_zero, map_sub, map_sub]
    exact sub_eq_zero.mpr hc.symm
  have h1 := (ValuationSubring.valuation_lt_one_iff O _).mp hmem
  rw [← (Valuation.isEquiv_valuation_valuationSubring w).lt_one_iff_lt_one] at h1
  exact h1

/-- `reduce ∘ ownChi`. -/
abbrev ownReduceRing : compAffineRing n hn w extendsValue z →+* Dz :=
  (suzukiChartModels n hn w extendsValue dense z).reduce.comp (ownChi n hn w extendsValue dense z)

theorem ownReduceRing_base :
    (ownReduceRing n hn w extendsValue dense z).comp (algebraMap O[X] (compAffineRing n hn w extendsValue z)) =
      (algebraMap kc[X] Dz).comp (Polynomial.mapRingHom (resO n w extendsValue dense)) := by
  rw [RingHom.comp_assoc, chartLift_algebraMap _ _ _ (suzukiAffineMap n hn w extendsValue z)
    (suzukiAffineMap_base n hn w extendsValue z) _ (ownChi_spec n hn w extendsValue dense z)]
  apply RingHom.ext
  intro q
  rw [RingHom.comp_apply, RingHom.comp_apply, canonicalReduce_chartIntegral, ← RingHom.comp_apply _
    (integralPolynomial w), gaussReduce_integralPolynomial _ (resO n w extendsValue dense)
    (resO_small n hn w extendsValue dense)]
  rfl

/-- The leaf `ν₀`-chart ring map `coverARing 2 (wittCoverG leaf₀ leaf₁) → LA`. -/
abbrev leafAlpha : coverARing 2 (wittCoverG (leaf₀ n z) (leaf₁ n z)) →+* Nu.LA kc n :=
  Nu.alpha n (leafConstant_ne_zero n z) (leaf₀ n z) (leaf₀_eq n z)
    (wittCoverG (leaf₀ n z) (leaf₁ n z)) rfl

/-- The presentation `D_z ≃ LA`. -/
abbrev leafPresentation : Dz ≃ₐ[kc] Nu.LA kc n :=
  quadraticASPresentation n (leafConstant n z) (leafConstant_ne_zero n z)

/-- The closed-fibre base change of the affine chart ring. -/
abbrev ownBaseChange : compAffineRing n hn w extendsValue z →+*
    coverARing 2 (wittCoverG (leaf₀ n z) (leaf₁ n z)) :=
  coverABaseChange 2 (compG n hn w extendsValue z) (wittCoverG (leaf₀ n z) (leaf₁ n z))
    (asAffineBaseChangeTo eR 2 _ (leaf₀ n z) (compF₀_reduce n hn w extendsValue z eR heR))
    (wittCoverG_baseChangeTo eR _ _ _ _ _ (compF₁_reduce n hn w extendsValue z eR heR))

/-- `P⁻¹ ∘ alpha ∘ base change : R → D_z`. -/
abbrev ownModelRing : compAffineRing n hn w extendsValue z →+* Dz :=
  (leafPresentation n z).symm.toRingHom.comp
    ((leafAlpha n z).comp (ownBaseChange n hn w extendsValue dense z))

theorem leafPresentation_symm_phi (p : kc[X]) :
    (leafPresentation n z).symm (algebraMap kc[X] (Nu.LA kc n) (Nu.phiPoly (leafConstant n z) p)) =
      algebraMap kc[X] Dz p := by
  have h := Polynomial.ringHom_ext (f := ((leafPresentation n z).symm.toRingHom.comp
      ((algebraMap kc[X] (Nu.LA kc n)).comp (Nu.phiPoly (leafConstant n z)))))
    (g := algebraMap kc[X] Dz) (fun c => by
      rw [RingHom.comp_apply, RingHom.comp_apply, Nu.phiPoly_C, Nu.LA_C]
      change (leafPresentation n z).symm (algebraMap kc (Nu.LA kc n) c) = _
      rw [AlgEquiv.commutes, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply])
    (by
      rw [RingHom.comp_apply, RingHom.comp_apply, Nu.phiPoly_X]
      change (leafPresentation n z).symm _ = _
      rw [← quadraticASPresentation_base_X n (leafConstant n z) (leafConstant_ne_zero n z)]
      exact (leafPresentation n z).symm_apply_apply _)
  exact RingHom.congr_fun h p

theorem ownModelRing_base :
    (ownModelRing n hn w extendsValue dense z).comp (algebraMap O[X] (compAffineRing n hn w extendsValue z)) =
      (algebraMap kc[X] Dz).comp (Polynomial.mapRingHom (resO n w extendsValue dense)) := by
  apply RingHom.ext
  intro q
  rw [RingHom.comp_apply, RingHom.comp_apply, IsScalarTower.algebraMap_apply O[X]
    (asAffineRing O 2 (compF₀ n hn w extendsValue z)) (compAffineRing n hn w extendsValue z)]
  change (leafPresentation n z).symm (leafAlpha n z (ownBaseChange n hn w extendsValue dense z
    (AdjoinRoot.of _ (algebraMap O[X] _ q)))) = _
  rw [ownBaseChange, coverABaseChange, rootMap_of, asAffineBaseChangeTo_algebraMap,
    ← AdjoinRoot.algebraMap_eq, Nu.alpha_of, Nu.alpha₁_of, leafPresentation_symm_phi]
  rfl

/-- **The ring identity behind the own-disc reduction.** -/
theorem ownReduceRing_eq_deck :
    ∃ b : W₂ (ZMod 2), (wittDeckEquiv (originalSuzukiConstantQuadraticPhase n z) b).toRingHom.comp
      (ownModelRing n hn w extendsValue dense z) = ownReduceRing n hn w extendsValue dense z := by
  haveI : IsDomain Dz := Suzuki.SuzukiEndpoint.outerSpecialAlgebra_isDomain n z
  haveI : CharP Dz 2 := charP_of_injective_algebraMap
    (wittAlgebra_base_injective (originalSuzukiConstantQuadraticPhase n z)) 2
  refine deck_of_lifts (originalSuzukiConstantQuadraticPhase n z)
    (Polynomial.mapRingHom (resO n w extendsValue dense)) ?_ _ _
    (ownReduceRing_base n hn w extendsValue dense z) (ownModelRing_base n hn w extendsValue dense z)
  rw [Polynomial.coe_mapRingHom, compF₀_reduce n hn w extendsValue z eR heR,
    compF₁_reduce n hn w extendsValue z eR heR]
  exact (W₂.eq_pair _).symm

end Suzuki

end Suzuki.ComponentModel.OwnReduce

#print axioms Suzuki.ComponentModel.OwnReduce.primeAS_two_hom_ext
#print axioms Suzuki.ComponentModel.OwnReduce.primeAS_two_witt
#print axioms Suzuki.ComponentModel.OwnReduce.deck_of_lifts
#print axioms Suzuki.ComponentModel.OwnReduce.ownReduceRing_base
#print axioms Suzuki.ComponentModel.OwnReduce.leafPresentation_symm_phi
#print axioms Suzuki.ComponentModel.OwnReduce.ownModelRing_base
#print axioms Suzuki.ComponentModel.OwnReduce.ownReduceRing_eq_deck
