/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.SuzukiEndpoint.ChartSide
import Full.SuzukiEndpoint.FiniteToRational
import ReeGeometricMonodromyFromCharts
import SuzukiFixedIntegralBettiSource
import ReeCohomologySinglePuncture

/-! # The outer Suzuki space: fixed vectors modulo a kernel from the chart image

For a proper model `P` of the outer Suzuki cover over the common chart field,
with geometric fibre `P_Ω`, open `J : X_Ω → P_Ω` and bijective
forget-supports map, the Suzuki chart image (`SuzukiAlgebraicChartImage` for
`J`) gives stable subspaces `K ≤ W` of `H¹_c(X_Ω, E)` with
`dim W - dim K ≥ 2D` on whose quotient every isometric automorphism of `Ω`
over the chart field acts trivially (`suzukiOuterFixedModKernel`). The
forget-supports map is bijective as soon as the boundary of `J` is a single
rational point (`outerCompact_bijective_of_onePoint`). -/
noncomputable section
namespace Suzuki.SuzukiEndpoint
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic Polynomial Module
open Katz.FiniteCoefficients Katz.GaussChartSpecialization Suzuki.ChartImage
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

variable (n : ℕ) {P : Scheme} (p : P ⟶ Spec (.of (OuterChartField n)))
  (j : Spec (.of (OuterOriginalAlgebra n)) ⟶ P) (hOver : j ≫ p = outerAffineStructure n)

/-- Every geometric fibre of the compactification has exactly one point
outside the outer affine cover, and it is rational. -/
def OuterOnePointAtInfinity : Prop :=
  ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (OuterChartField n) Ω],
    ∃ z : Spec (.of Ω) ⟶ pullback p (Spec.map (CommRingCat.ofHom (algebraMap (OuterChartField n) Ω))),
      z ≫ pullback.snd _ _ = 𝟙 _ ∧
      Set.range z = (pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap (OuterChartField n) Ω))) ⁻¹'
        Set.range j)ᶜ

theorem outerGeometricProperOpen_range {Ω : Type} [Field Ω] [Algebra (OuterChartField n) Ω]
    [IsOpenImmersion j] :
    Set.range (outerGeometricProperOpen n (Ω := Ω) p j hOver) =
      pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap (OuterChartField n) Ω))) ⁻¹'
        Set.range j := by
  have h := outerGeometricProperOpen_cartesian n (Ω := Ω) p j hOver
  have e : Set.range (outerGeometricProperOpen n (Ω := Ω) p j hOver) =
      Set.range (pullback.fst (pullback.fst p (Spec.map (CommRingCat.ofHom
        (algebraMap (OuterChartField n) Ω)))) j) := by
    have hs : Function.Surjective h.isoPullback.hom := h.isoPullback.hom.homeomorph.surjective
    rw [← h.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      hs.range_eq, Set.image_univ]
  rw [e, IsOpenImmersion.range_pullbackFst]
  rfl

/-- One rational point at infinity makes the forget-supports map bijective. -/
theorem outerCompact_bijective_of_onePoint {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    [Algebra (OuterChartField n) Ω] [IsProper p] [IsOpenImmersion j]
    (L : Type) [Field L] [TopologicalSpace L] [IsTopologicalRing L] [T2Space L]
    (one : OuterOnePointAtInfinity n p j) :
    Function.Bijective (compactToProperHOne L (outerGeometricProperOpen n (Ω := Ω) p j hOver)) := by
  obtain ⟨z, hz, hrange⟩ := one Ω
  apply Katz.FiniteBoundary.singlePoint_compactToProper_bijective L
    (outerGeometricProperOpen n (Ω := Ω) p j hOver) (outerGeometricProperStructure n (Ω := Ω) p) z hz
  rw [outerGeometricProperOpen_range n p j hOver]
  exact hrange

variable (hn : 1 ≤ n) [Fintype (SuzukiField n)ˣ]
  {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharP Ω 2] [Algebra (OuterChartField n) Ω]
  (v : Valuation Ω NNReal) [v.IsNontrivial]
  (extendsValue : ∀ x, v (algebraMap (OuterChartField n) Ω x) = originalSuzukiSecondRealValuation n x)
  (dense : Dense {x : WithAbs (valuationRealAbsoluteValue v) | IsAlgebraic (OuterChartField n) x.ofAbs})
  (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : GeometricConstants)]
local notation "E" => (fourthCoefficientField ℓ : Type)
local notation "J" => outerGeometricProperOpen n (Ω := Ω) p j hOver

omit [IsAlgClosed Ω] [NeZero (ℓ : GeometricConstants)] in
theorem neZero_of_charTwo (hℓ : ℓ ≠ 2) : NeZero (ℓ : Ω) := by
  refine ⟨fun h => hℓ ?_⟩
  have hd : 2 ∣ ℓ := (CharP.cast_eq_zero_iff Ω 2 ℓ).mp h
  exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (Fact.out : ℓ.Prime)).mp hd).symm

omit [IsAlgClosed Ω] [CharP Ω 2] [NeZero (ℓ : GeometricConstants)] in
set_option backward.isDefEq.respectTransparency true in
/-- An isometric automorphism of `Ω` over the chart field, lifted to a
compact pair over the generic curve along the ambient automorphism, acts
compatibly with both chart restrictions (identity on the residue side). -/
theorem suzukiInertiaNatural (gabber : AffineHenselianFiniteHOne ℓ) {Q : Scheme.{0}}
    {j₁ : Spec (CommRingCat.of (OuterGeometricAlgebra n Ω)) ⟶ Q}
    (σ : Ω ≃ₐ[OuterChartField n] Ω) (hσ : ∀ x, v (σ x) = v x) (b : CompactPairAut j₁)
    (hb : b.affine.hom = Spec.map (CommRingCat.ofHom
      (outerGeometricAmbientAut n σ.toRingEquiv σ.commutes).toRingHom)) :
    commonChartNatural (suzukiAlgebraicSpecialMap n hn v extendsValue dense)
      (suzukiAlgebraicGenericMap n hn v extendsValue dense j₁)
      (outerResidueIdentity n).proper.hom b.proper.hom ℓ := by
  have nat := suzukiChartNaturality n hn v extendsValue dense ℓ gabber j₁
  let t := outerGeometricInertiaTransition n v extendsValue (σ := σ.toRingEquiv)
    (preserves := hσ) (fixes := σ.commutes) hn (selectedOuterChartEquiv n hn) dense
  apply nat t (outerResidueIdentity n) b
  · change 𝟙 _ = Spec.map (CommRingCat.ofHom t.residual.toRingHom)
    rw [show t.residual = RingEquiv.refl _ from
      outerGeometricInertiaTransition_residual n v extendsValue σ.toRingEquiv hσ σ.commutes
        hn (selectedOuterChartEquiv n hn) dense]
    exact (Spec.map_id _).symm
  · exact hb

include extendsValue dense in
/-- Fixed vectors modulo a kernel in the outer compact cohomology, from the
Suzuki chart image and the standard finite-coefficient inputs. -/
theorem suzukiOuterFixedModKernel [IsProper p] [IsOpenImmersion j] (hℓ : ℓ ≠ 2)
    (torsors : FiniteHOneTorsorRepresentation ℓ) (gabber : AffineHenselianFiniteHOne ℓ)
    (finite : ProperFiniteHOne ℓ) (betti : ProperCurveIntegralBetti ℓ)
    (bij : Function.Bijective (compactToProperHOne E J))
    [FiniteDimensional E (CompactHOne E J)]
    (image : SuzukiAlgebraicChartImage n hn v extendsValue dense ℓ J) :
    ∃ Wsp Ksp : Submodule E (CompactHOne E J), Ksp ≤ Wsp ∧
      2 * D n + finrank E Ksp ≤ finrank E Wsp ∧
      ∀ σ : Ω ≃ₐ[OuterChartField n] Ω, (∀ x, v (σ x) = v x) →
        ∀ y ∈ Wsp, compactHOneAction E (outerGeometricProperPairAut n p j hOver σ) y - y ∈ Ksp := by
  classical
  letI : CharZero E := Algebra.charZero_of_charZero ℚ_[ℓ] E
  letI : Algebra ℤ_[ℓ] E := ((algebraMap ℚ_[ℓ] E).comp (algebraMap ℤ_[ℓ] ℚ_[ℓ])).toAlgebra
  letI : IsScalarTower ℤ_[ℓ] ℚ_[ℓ] E := IsScalarTower.of_algebraMap_eq' rfl
  letI : NeZero (ℓ : Ω) := neZero_of_charTwo ℓ hℓ
  letI : ∀ r, Finite (ellAdicFiniteHOne (OuterGeometricProper n (Ω := Ω) p) ℓ r) := fun r =>
    finite (outerGeometricProperStructure n (Ω := Ω) p) r
  -- the residue side
  obtain ⟨loc, ⟨unionIso⟩⟩ := outerResidueLocalization n ℓ E (onePunctureLocalization ℓ E)
  have rank := outerResidueCompactHOne_finrank n E unionIso
    (outerResidueBettiFromIntegral n ℓ hn E betti)
  letI : IsProper (outerResidueStructureMap n) := outerResidueStructureMap_proper n
  let ι₀ := compactToProperRational ℓ E (outerResidueOpen n) (outerResidueStructureMap n)
  have hι₀ : Function.Injective ι₀ :=
    compactToProperRational_injective ℓ E (outerResidueOpen n) (outerResidueStructureMap n) loc
  -- the chart side
  let I := {σ : Ω ≃ₐ[OuterChartField n] Ω // ∀ x, v (σ x) = v x}
  let pair : I → CompactPairAut J := fun σ => outerGeometricProperPairAut n p j hOver σ.1
  have hw : ∀ σ : I, commonChartNatural (suzukiAlgebraicSpecialMap n hn v extendsValue dense)
      (suzukiAlgebraicGenericMap n hn v extendsValue dense J)
      (outerResidueIdentity n).proper.hom (pair σ).proper.hom ℓ := fun σ =>
    suzukiInertiaNatural n hn v extendsValue dense ℓ gabber σ.1 σ.2 (pair σ)
      (outerGeometricProperPairAut_affine n p j hOver σ.1)
  let w : I → ∀ r, schemeChartLevel (suzukiAlgebraicChart n hn v) ℓ r →+
      schemeChartLevel (suzukiAlgebraicChart n hn v) ℓ r := fun σ => Classical.choose (hw σ)
  have natural₀ := fun σ => (Classical.choose_spec (hw σ)).1
  have natural₁ := fun σ => (Classical.choose_spec (hw σ)).2
  obtain ⟨Wsp, Ksp, hKW, hdim, hfix⟩ := fixedModKernel_of_finiteCharts ℓ E
    (schemeChartLevel (suzukiAlgebraicChart n hn v) ℓ)
    (fun r => schemeChartRestriction (suzukiAlgebraicSpecialMap n hn v extendsValue dense) ℓ r)
    (fun r => schemeChartRestriction (suzukiAlgebraicGenericMap n hn v extendsValue dense J) ℓ r)
    (schemeChartStep (suzukiAlgebraicChart n hn v) ℓ)
    (schemeChartRestriction_step _ ℓ) (schemeChartRestriction_step _ ℓ)
    (suzukiSpecialMap_injective n hn v extendsValue dense ℓ torsors) image
    J (outerGeometricProperStructure n (Ω := Ω) p) bij ι₀ hι₀ pair w natural₀ natural₁
  refine ⟨Wsp, Ksp, hKW, ?_, fun σ hσ y hy => hfix ⟨σ, hσ⟩ y hy⟩
  rw [rank] at hdim
  exact hdim

end Suzuki.SuzukiEndpoint
