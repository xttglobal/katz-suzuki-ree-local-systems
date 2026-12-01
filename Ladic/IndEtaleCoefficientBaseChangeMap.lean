/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IndEtaleHenselizationModules

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The algebra unit followed by neighborhood evaluation is the
canonical tensor-product inclusion. This follows from the adjunction
triangle and retains the specified unit used in coefficient transport. -/
theorem indEtaleHenselization_unit_evaluation (R S : Type u)
    [CommRing R] [CommRing S] [Algebra R S] (A : IndEtaleAlgebra R) :
    let B := (indEtaleBaseChangeFunctor R S).obj A
    letI : Algebra R B.obj := Algebra.compHom B.obj (algebraMap R S)
    ∀ a : A.obj, (etaleNeighborhoodEvaluation R B.obj).hom
      (((indEtaleHenselizationAdjunction R S).unit.app A).hom.hom a) =
        (1 ⊗ₜ[R] a : S ⊗[R] A.obj) := by
  let B := (indEtaleBaseChangeFunctor R S).obj A
  letI : Algebra R B.obj := Algebra.compHom B.obj (algebraMap R S)
  let η := (indEtaleHenselizationAdjunction R S).unit.app A
  change ∀ a : A.obj, (etaleNeighborhoodEvaluation R B.obj).hom (η.hom.hom a) =
    (1 ⊗ₜ[R] a : S ⊗[R] A.obj)
  intro a
  have ht := congrArg (fun f : B ⟶ B => f.hom.hom (1 ⊗ₜ[R] a))
    ((indEtaleHenselizationAdjunction R S).left_triangle_components A)
  change ((indEtaleHenselizationAdjunction R S).counit.app B).hom.hom
    ((Algebra.TensorProduct.map (AlgHom.id S S) η.hom.hom) (1 ⊗ₜ[R] a)) =
      (1 ⊗ₜ[R] a : S ⊗[R] A.obj) at ht
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    indEtaleHenselization_counit_one_tmul] at ht
  exact ht

/-- On sections the coefficient map of module direct image is precisely
pullback along the tensor-product projection Spec((R/I) ⊗ A) → Spec(A).
Thus the ringed adjunction uses the geometric coefficient map. -/
theorem indEtaleClosedCoefficientBaseChange_app_apply
    (R : Type u) [CommRing R] (I : Ideal R)
    (K : Type (u + 1)) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [T1Space K]
    (A : IndEtaleAlgebra R) (s : C(PrimeSpectrum A.obj, K))
    (p : PrimeSpectrum ((R ⧸ I) ⊗[R] A.obj)) :
    (show C(PrimeSpectrum ((R ⧸ I) ⊗[R] A.obj), K) from
      ((indEtaleClosedCoefficientBaseChange R I K).hom.app (op (.op A))) s) p =
      s (PrimeSpectrum.comap (Algebra.TensorProduct.includeRight :
        A.obj →ₐ[R] (R ⧸ I) ⊗[R] A.obj).toRingHom p) := by
  let B := (indEtaleBaseChangeFunctor R (R ⧸ I)).obj A
  letI : Algebra R B.obj := Algebra.compHom B.obj (algebraMap R (R ⧸ I))
  let η := (indEtaleHenselizationAdjunction R (R ⧸ I)).unit.app A
  change s (PrimeSpectrum.comap η.hom.hom.toRingHom
      (PrimeSpectrum.comap (etaleNeighborhoodEvaluation R B.obj).hom.toRingHom p)) = _
  rw [← PrimeSpectrum.comap_comp_apply]
  congr 2
  apply RingHom.ext
  intro a
  exact indEtaleHenselization_unit_evaluation R (R ⧸ I) A a

end Ladic
