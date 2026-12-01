/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGeometricOuterCharts
import SuzukiOuterResidueCompactification

/-! The geometric specialization map with the Suzuki charts and the full
compact cohomology of their product-spectrum source. -/
noncomputable section
namespace Suzuki
open AlgebraicGeometry CategoryTheory Ladic Polynomial
open Katz.GaussChartSpecialization

def outerResidueIdentity (n : ℕ) : CompactPairAut (outerResidueOpen n) :=
  ⟨Iso.refl _, Iso.refl _, by simp⟩

set_option maxHeartbeats 1800000 in
/-- A single specialization map for the complete selected outer cohomology.
Over the common splitting field every compatible coefficient lift acts
trivially on the algebraic residue pair. -/
theorem outerGeometricSpecialization_overM
    (n : ℕ) (hn : 1 ≤ n) [Fintype (SuzukiField n)ˣ]
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra (OuterChartField n) Ω]
    (v : Valuation Ω NNReal) [v.IsNontrivial] [CompleteSpace (WithAbs (valuationRealAbsoluteValue v))]
    (extendsValue : ∀ x, v (algebraMap (OuterChartField n) Ω x) =
      originalSuzukiSecondRealValuation n x)
    (dense : Dense {x : WithAbs (valuationRealAbsoluteValue v) |
      IsAlgebraic (OuterChartField n) x.ofAbs})
    (chosen : ∀ z : (SuzukiField n)ˣ, ChartModelEquiv (originalSuzukiSecondRealValuation n)
      (originalSuzukiSecondConstantEmbedding n) (outerChartCentre n hn z) (outerChartScale n)
      (OuterOriginalAlgebra n) (OuterSpecialAlgebra n z))
    (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : GeometricConstants)]
    (E : Type) [NormedField E] [NormedAlgebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E]
    {P : Scheme} (j : Spec (.of (OuterGeometricAlgebra n Ω)) ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ Spec (.of Ω)) [IsProper p]
    (hOver : j ≫ p = Spec.map (CommRingCat.ofHom
      ((algebraMap (Polynomial Ω) (OuterGeometricAlgebra n Ω)).comp Polynomial.C)))
    (hCompact : Function.Injective (compactToProperHOne E (outerResidueOpen n))) :
    letI : IsProper (outerResidueStructureMap n) := outerResidueStructureMap_proper n
    letI : Smooth (outerResidueStructureMap n) := outerResidueStructureMap_smooth n hn
    let charts := outerGeometricSmoothCharts n v extendsValue hn chosen dense
    let reduction := outerGeometricGaussReduction n v extendsValue hn chosen dense
    let models := fun i => outerGeometricChartEquiv n v (extendsValue := extendsValue) hn i (chosen i)
    CanonicalChartSpecializationStatement v (outerGeometricConstants n) (outerGeometricCentre n hn)
      (fun _ => outerGeometricScale n) (OuterGeometricAlgebra n Ω) (OuterSpecialAlgebra n)
      charts reduction models ℓ E j p (outerResidueOpen n) (outerResidueStructureMap n) →
    ∃ specialize : CompactHOne E (outerResidueOpen n) →ₗ[E] CompactHOne E j,
      Function.Injective specialize ∧
      ∀ (σ : Ω ≃+* Ω) (_preserves : ∀ x, v (σ x) = v x)
        (fixes : ∀ x, σ (algebraMap (OuterChartField n) Ω x) =
          algebraMap (OuterChartField n) Ω x)
        (target : CompactPairAut j),
        target.affine.hom = Spec.map
          (CommRingCat.ofHom (outerGeometricAmbientAut n σ fixes).toRingHom) →
        SmoothChartHOneNatural E specialize (outerResidueIdentity n) target := by
  dsimp only
  intro published
  obtain ⟨specialize, hinj, hnat⟩ := published hOver
    (outerResidueOpen_over n) (outerResidueOpen_dense n)
  refine ⟨specialize, ?_, ?_⟩
  · intro x y hxy
    let V : Submodule E (CompactHOne E (outerResidueOpen n)) := ⊤
    have hV : Function.Injective (fun z : V => compactToProperHOne E (outerResidueOpen n) z.val) :=
      fun _ _ h => Subtype.ext (hCompact h)
    let x₀ : V := ⟨x, Submodule.mem_top⟩
    let y₀ : V := ⟨y, Submodule.mem_top⟩
    have he : x₀ = y₀ := hinj V hV (show specialize x₀.val = specialize y₀.val from hxy)
    exact congrArg Subtype.val he
  · intro σ preserves fixes target htarget
    let t := outerGeometricInertiaTransition n v extendsValue (σ := σ) (preserves := preserves) (fixes := fixes) hn chosen dense
    apply hnat t (outerResidueIdentity n) target
    · change 𝟙 _ = Spec.map (CommRingCat.ofHom t.residual.toRingHom)
      rw [show t.residual = RingEquiv.refl _ from
        outerGeometricInertiaTransition_residual n v extendsValue σ preserves fixes hn chosen dense]
      exact (Spec.map_id _).symm
    · exact htarget

/-- Identify the image of the specialization in the fixed vectors of all
compatible geometric lifts. The action of the identity pair is the degree-one
identity part of cohomological functoriality. -/
theorem outerSpecialization_image_fixed (n : ℕ) (E : Type)
    [Field E] [TopologicalSpace E] [IsTopologicalRing E]
    {U P : Scheme} {j : U ⟶ P} [IsOpenImmersion j]
    {G : Type} (action : G → CompactPairAut j)
    (specialize : CompactHOne E (outerResidueOpen n) →ₗ[E] CompactHOne E j)
    (identity : compactHOneAction E (outerResidueIdentity n) = LinearMap.id)
    (natural : ∀ g, SmoothChartHOneNatural E specialize (outerResidueIdentity n) (action g))
    (g : G) (x : CompactHOne E (outerResidueOpen n)) :
    compactHOneAction E (action g) (specialize x) = specialize x := by
  have h := DFunLike.congr_fun (natural g) x
  change specialize (compactHOneAction E (outerResidueIdentity n) x) =
    compactHOneAction E (action g) (specialize x) at h
  rw [identity, LinearMap.id_apply] at h
  exact h.symm

end Suzuki
