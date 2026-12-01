/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.AlgebraicGeometry.PullbackCarrier

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- The image of the spectrum map of a tensor extension is the
inverse image of the original spectrum image. -/
theorem tensor_comap_range (R B A : Type u)
    [CommRing R] [CommRing B] [CommRing A] [Algebra R B] [Algebra R A] :
    Set.range (PrimeSpectrum.comap (algebraMap B (B ⊗[R] A))) =
      PrimeSpectrum.comap (algebraMap R B) ⁻¹'
        Set.range (PrimeSpectrum.comap (algebraMap R A)) := by
  change Set.range (Spec.map (CommRingCat.ofHom (algebraMap B (B ⊗[R] A)))) = _
  rw [range_eq_range_of_surjective _ _ (pullbackSpecIso R B A).inv
    (pullbackSpecIso_inv_fst' R B A)]
  exact Scheme.Pullback.range_fst _ _

end Ladic
