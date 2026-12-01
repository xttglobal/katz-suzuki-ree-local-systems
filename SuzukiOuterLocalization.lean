/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiOuterResidueCohomology

/-! Localization for the finite coproduct of the one-punctured Suzuki
curves. The only cohomological hypothesis is the family-independent
localization and finite disjoint union formula. -/
noncomputable section
namespace Suzuki
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic
open Katz.GaussChartSpecialization
set_option autoImplicit false

abbrev ordinaryOne (E : Type) [Field E] [TopologicalSpace E] [IsTopologicalRing E] (X : Scheme) :=
  (largeCoefficientGlobalCohomology E X 1).obj (SheafOfModules.unit (largeCoefficientRing X E))

/-- Localization at one closed point on each member of a finite disjoint
union. H⁰ of each proper member surjects on its point via constants,
and H¹ of the residue point is zero over the algebraically closed field. -/
def OnePunctureLocalization (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [NormedField E]
    [NormedAlgebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E] : Prop :=
  ∀ {k : Type} [Field k] [IsAlgClosed k] [NeZero (ℓ : k)]
    {ι : Type} [Finite ι] {C U : Scheme}
    (p : C ⟶ Spec (.of k)) [IsProper p] (z : C)
    (j : U ⟶ ∐ (fun _ : ι => C)) [IsOpenImmersion j],
    (Set.range j)ᶜ = Set.range (fun i : ι => Sigma.ι (fun _ : ι => C) i z) →
    Function.Injective (compactToProperHOne E j) ∧
      Nonempty (CompactHOne E j ≃ₗ[E] (ι → ordinaryOne E C))

theorem outerResidueLocalization (n ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : GeometricConstants)]
    (E : Type) [NormedField E] [NormedAlgebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E]
    (localize : OnePunctureLocalization ℓ E) :
    Function.Injective (compactToProperHOne E (outerResidueOpen n)) ∧
      Nonempty (CompactHOne E (outerResidueOpen n) ≃ₗ[E]
          (OuterResidueLabel n → OuterResidueLocalHOne n E)) := by
  letI := quadraticGluedCurveStructureMap_isProper (K := GeometricConstants) n
  exact localize (ι := OuterResidueLabel n)
    (quadraticGluedCurveStructureMap (K := GeometricConstants) n)
    (quadraticGluedInfinityPoint (K := GeometricConstants) n)
    (outerResidueOpen n) (outerResidueOpen_affine_complement n)

/-- Riemann–Hurwitz for the smooth proper completion of an odd-pole
Artin–Schreier double cover, followed by the degree-one Betti formula. -/
def ArtinSchreierBetti (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [NormedField E]
    [NormedAlgebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E] : Prop :=
  ∀ {k : Type} [Field k] [CharP k 2] [IsAlgClosed k], ℓ ≠ 2 →
    (f : Polynomial k) → Odd f.natDegree → {P : Scheme} →
    (j : Spec (.of (ASAlgebra f)) ⟶ P) → [IsOpenImmersion j] → DenseRange j →
    (p : P ⟶ Spec (.of k)) → [IsProper p] → [Smooth p] →
    j ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k (ASAlgebra f))) →
    Module.finrank E (ordinaryOne E P) = f.natDegree - 1

theorem outerResidueBetti (n ℓ : ℕ) (hn : 1 ≤ n) [Fact ℓ.Prime] (hℓ : ℓ ≠ 2)
    (E : Type) [NormedField E] [NormedAlgebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E]
    (betti : ArtinSchreierBetti ℓ E) :
    Module.finrank E (OuterResidueLocalHOne n E) =
    2 * Module.finrank GeometricConstants (QuadraticNativeStructureDerivedCohomology (K := GeometricConstants) n 1) := by
  letI := quadraticGluedCurveStructureMap_isProper (K := GeometricConstants) n
  letI := quadraticGluedCurveStructureMap_smooth (K := GeometricConstants) n hn
  letI := quadraticGluedAffineInclusion_isOpenImmersion (K := GeometricConstants) n
  have hb := @betti GeometricConstants _ _ _ hℓ (quadraticASPolynomial (K := GeometricConstants) n)
    (quadraticASPolynomial_odd_degree n) (quadraticGluedCurve (K := GeometricConstants) n)
    (quadraticGluedAffineInclusion n) (quadraticGluedAffineInclusion_isOpenImmersion n)
    (quadraticGluedAffineInclusion_denseRange n) (quadraticGluedCurveStructureMap n)
    (quadraticGluedCurveStructureMap_isProper n) (quadraticGluedCurveStructureMap_smooth n hn)
    (quadraticGluedAffineInclusion_over n)
  rw [quadraticNativeStructureDerivedHOne_finrank_eq]
  simpa only [quadraticASPolynomial_natDegree, Nat.add_sub_cancel] using hb

/-- Pullback by the identical pair is the identity on cohomology. -/
def CompactIdentity (E : Type) [Field E] [TopologicalSpace E] [IsTopologicalRing E] : Prop :=
  ∀ {U P : Scheme} (j : U ⟶ P) [IsOpenImmersion j],
    compactHOneAction E (⟨Iso.refl U, Iso.refl P, by simp⟩ : CompactPairAut j) = LinearMap.id

end Suzuki
