/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.FiniteProjectiveDistinguishedChart
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import SuzukiOuterGeometricCompactification

/-! Embed a finite type affine scheme in a distinguished projective chart and
take its scheme-theoretic image. This gives a proper pair for the outer
Witt cover over its original field, before geometric base change. -/
noncomputable section
namespace Suzuki
open AlgebraicGeometry CategoryTheory Ladic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.gradedAlgebra

theorem affineCompactificationOfFiniteType {K A : Type} [Field K] [CommRing A]
    (f : K →+* A) (hf : f.FiniteType) :
    ∃ (P : Scheme) (j : Spec (.of A) ⟶ P) (p : P ⟶ Spec (.of K)),
      IsOpenImmersion j ∧ IsProper p ∧ j ≫ p = Spec.map (CommRingCat.ofHom f) := by
  classical
  letI := f.toAlgebra
  obtain ⟨ι, hι, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial'.mp hf
  letI := hι
  let ev := g.toRingHom.comp (finiteProjectiveChartToPolynomial ι K)
  have he : Function.Surjective ev :=
    hg.comp (finiteProjectiveDistinguishedChartEquiv ι K).symm.surjective
  let a := Spec.map (CommRingCat.ofHom ev)
  letI : IsClosedImmersion a := IsClosedImmersion.spec_of_surjective _ he
  let o := Proj.awayι (finiteProjectiveGrading (Option ι) K) (MvPolynomial.X none)
    (MvPolynomial.isHomogeneous_X K none) (by decide)
  let i := a ≫ o
  let q := finiteProjectiveStructure (Option ι) K
  letI : IsNoetherianRing A := isNoetherianRing_of_surjective _ _ g.toRingHom hg
  letI : IsImmersion i := by dsimp [i]; infer_instance
  refine ⟨i.image, i.toImage, i.imageι ≫ q, inferInstance, inferInstance, ?_⟩
  rw [← Category.assoc, Scheme.Hom.toImage_imageι]
  simp only [i, a, o, q, finiteProjectiveStructure, Category.assoc, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp]
  congr 1
  ext x
  change g (finiteProjectiveChartToPolynomial ι K (finiteProjectiveChartConstant ι K x)) = f x
  rw [finiteProjectiveChartToPolynomial_constant]
  exact g.commutes x

theorem outerAffineProjectiveCompactification (n : ℕ) :
    ∃ (P : Scheme) (j : Spec (.of (OuterOriginalAlgebra n)) ⟶ P)
      (p : P ⟶ Spec (.of (OuterChartField n))),
      IsOpenImmersion j ∧ IsProper p ∧ j ≫ p = outerAffineStructure n :=
  affineCompactificationOfFiniteType _ (HasRingHomProperty.Spec_iff.mp (outerAffineStructure_finiteType n))

end Suzuki
