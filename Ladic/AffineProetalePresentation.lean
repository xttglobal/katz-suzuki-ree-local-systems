/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AffineProetaleRefinement

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Every affine object of the small pro-étale site over Spec(R)
is isomorphic in that site to the object of a weakly étale R-algebra. -/
theorem proetale_affine_exists_algebra (R : Type u) [CommRing R]
    (U : (Spec (.of R)).ProEt) [IsAffine U.left] :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B)
      (_ : Algebra.WeaklyEtale R B), Nonempty (U ≅ affineProetaleObject R B) := by
  let B : CommRingCat := Γ(U.left, ⊤)
  let f : Spec B ⟶ Spec (.of R) := U.left.isoSpec.inv ≫ U.hom
  haveI : WeaklyEtale f := by dsimp [f]; infer_instance
  obtain ⟨φ, hφ : Spec.map φ = f⟩ := Spec.homEquiv.symm.surjective f
  letI : Algebra R B := φ.hom.toAlgebra
  haveI : Algebra.WeaklyEtale R B := (weaklyEtale_spec_iff φ).mp
    (hφ.symm ▸ (inferInstanceAs (WeaklyEtale f)))
  refine ⟨B, inferInstance, inferInstance, inferInstance,
    ⟨MorphismProperty.Over.isoMk U.left.isoSpec ?_⟩⟩
  change U.left.isoSpec.hom ≫ Spec.map φ = U.hom
  rw [hφ]
  change U.left.isoSpec.hom ≫ (U.left.isoSpec.inv ≫ U.hom) = U.hom
  simp

end Ladic
