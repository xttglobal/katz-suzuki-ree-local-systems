/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeCohomologyBoundaryPoints
import ReeCohomologyNestedSupports
import ReeCompactCharacterComparison

/-! The finite-boundary calculation follows from ordinary open/closed
excision for a proper closed complement. The left and right boundary
cohomology groups are computed on a finite disjoint union of rational
points, including the case of a nonreduced original boundary. -/
noncomputable section
namespace Katz.FiniteBoundary
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Ladic
open Katz.GaussChartSpecialization
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 650000

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [NormedField E] [NormedAlgebra ℚ_[ℓ] E]
  [FiniteDimensional ℚ_[ℓ] E]
abbrev boundaryCohomology (X : Scheme) (n : ℕ) := (largeCoefficientGlobalCohomology E X n).obj
  (SheafOfModules.unit (largeCoefficientRing X E))

/-- The degree-zero and degree-one fragment of the functorial compact-support
excision sequence, for the unit coefficients on a separated finite-type scheme
and a proper closed complement. The boundary map commutes with isomorphisms
of pairs inducing the identity on the closed subscheme.
Bhatt–Scholze, *The pro-étale topology for schemes*, Lemmas 6.1.8–6.1.12
and 6.2.3, followed by derived global sections. -/
structure CompactExcision : Prop where
  exactSequence : ∀ {K : Type} [Field K] [IsAlgClosed K] [NeZero (ℓ : K)]
      {W V P Z : Scheme} (i : W ⟶ V) [IsOpenImmersion i] (j : V ⟶ P)
      [IsOpenImmersion j] (p : P ⟶ Spec (.of K)) [IsProper p]
      (z : Z ⟶ V) [IsClosedImmersion z] [IsProper (z ≫ j ≫ p)],
      Set.range z = (Set.range i)ᶜ →
      ∃ (δ : boundaryCohomology E Z 0 →ₗ[E] CompactHOne E (i ≫ j)) (g : CompactHOne E j →ₗ[E] boundaryCohomology E Z 1),
        LinearMap.range δ = LinearMap.ker (compactInclusion E i j) ∧
        LinearMap.range (compactInclusion E i j) = LinearMap.ker g ∧
        ∀ (a : CompactPairAut (i ≫ j)) (b : CompactPairAut j), a.proper = b.proper →
          a.affine.hom ≫ i = i ≫ b.affine.hom → z ≫ b.affine.hom = z →
          ∀ y, compactHOneAction E a (δ y) = δ y

theorem finiteBoundaryLocalization (ex : CompactExcision ℓ E) :
    Ree.FourierGrossStalk.FiniteBoundaryLocalization ℓ E where
  exactSequence := by
    intro K _ _ _ W V P Z i _ j _ p _ z _ finite complement
    let f := z ≫ j ≫ p
    letI : IsFinite f := finite
    let q := boundaryPointUnion f
    let z' := q ≫ z
    letI : IsClosedImmersion z' := inferInstanceAs (IsClosedImmersion (boundaryPointUnion f ≫ z))
    letI : IsProper (z' ≫ j ≫ p) := by
      change IsProper ((q ≫ z) ≫ j ≫ p)
      rw [Category.assoc]
      exact inferInstanceAs (IsProper (boundaryPointUnion f ≫ f))
    have cmp : Set.range z' = (Set.range i)ᶜ := by
      rw [← complement]
      change Set.range (z ∘ q) = Set.range z
      exact (boundaryPointUnion_bijective f).2.range_comp _
    obtain ⟨δ, g, hd, hg, hn⟩ := ex.exactSequence i j p z' cmp
    let h := pointUnionHZero f E
    let d := δ.comp h.symm.toLinearMap
    refine ⟨d, compactInclusion E i j, ?_, ?_, ?_⟩
    · simpa only [d, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top] using hd
    · letI := ModuleCat.subsingleton_of_isZero (pointUnion_positive f E 0)
      intro y
      have hy : y ∈ LinearMap.range (compactInclusion E i j) := by
        rw [hg]
        exact Subsingleton.elim _ _
      exact hy
    · intro a₀ a ha
      refine ⟨fun x => LinearMap.congr_fun (compactInclusion_naturality E i j _ a rfl) x, ?_⟩
      intro hz y
      apply hn _ a rfl ha
      change (q ≫ z) ≫ a.affine.hom = q ≫ z
      rw [Category.assoc, hz]

end Katz.FiniteBoundary
