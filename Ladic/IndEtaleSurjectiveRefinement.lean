/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IndEtaleAlgebraSpec

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- The affine ind-étale refinement retains surjectivity, rather than
only the covering-sieve assertion of the basis theorem. -/
theorem proetale_affine_exists_indEtale_surjective (R : Type u) [CommRing R]
    (U : (Spec (.of R)).ProEt) [IsAffine U.left] :
    ∃ (B : IndEtaleAlgebra R) (f : (indEtaleAlgebraSpec R).obj (.op B) ⟶ U),
      Surjective f.left := by
  obtain ⟨A, hA, hRA, hwA, ⟨e⟩⟩ := proetale_affine_exists_algebra R U
  letI := hA
  letI := hRA
  haveI := hwA
  obtain ⟨B, hB, hRB, hAB, ht, hi, hAi, hf, hw, hc⟩ :=
    affineProetale_exists_indEtale_cover R A
  letI := hB
  letI := hRB
  letI := hAB
  haveI := ht
  haveI := hf
  haveI := indEtale_weaklyEtale R B hi
  let g := affineProetaleMap R A B
  haveI : Surjective g.left :=
    ((flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap A B))).mpr
      (RingHom.faithfullyFlat_algebraMap_iff.mpr hf)).2
  refine ⟨⟨.of R B, hi⟩, g ≫ e.inv, ?_⟩
  change Surjective (g.left ≫ e.inv.left)
  infer_instance

end Ladic
