/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtaleKanClassicalDescent

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic

/-- The affine extension of an étale sheaf satisfies descent along every
faithfully flat ind-étale cover of an ind-étale base algebra. This is the
covering-equalizer step of Bhatt–Scholze Lemma 5.1.1. -/
noncomputable def etaleKan_sheaf_cover_isLimit
    (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]
    (S : Sheaf (smallEtaleTopology (Scheme.Spec.obj (.op (.of R)))) (Type (u + 1)))
    (hB : IsIndEtale R B) (C : CommAlgCat.{u} B)
    [Module.FaithfullyFlat B C] (hC : IsIndEtale B C) :
    IsLimit (tensorCechFork B (commAlgRestrict R B ⋙
      (etaleAlgebraInclusion R).leftKanExtension (etaleAffinePresheaf R S)) C) :=
  etaleKan_cover_descent_from_classical R B (etaleAffinePresheaf R S) hB C hC
    (etaleKan_classical_cover_isLimit R S)

end Ladic
