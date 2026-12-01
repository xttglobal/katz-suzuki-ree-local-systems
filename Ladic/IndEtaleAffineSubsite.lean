/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IndEtaleAffineBasis
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- The full subcategory of ind-étale affine objects over Spec(R). -/
abbrev IndEtaleAffineSite (R : Type u) [CommRing R] :=
  (show ObjectProperty (Spec (.of R)).ProEt from IsIndEtaleAffineObject R).FullSubcategory

/-- Inclusion into the small pro-étale site. -/
noncomputable abbrev indEtaleAffineInclusion (R : Type u) [CommRing R] :
    IndEtaleAffineSite R ⥤ (Spec (.of R)).ProEt :=
  (show ObjectProperty (Spec (.of R)).ProEt from IsIndEtaleAffineObject R).ι

/-- Covering density follows from the checked covering sieve. -/
instance indEtaleAffineInclusion_coverDense (R : Type u) [CommRing R] :
    (indEtaleAffineInclusion R).IsCoverDense (ProEt.topology (Spec (.of R))) where
  is_cover U := by
    apply (ProEt.topology (Spec (.of R))).superset_covering _
      (indEtaleAffineSieve_covering R U)
    apply (Sieve.generate_le_iff _ _).mpr
    intro V f hV
    exact ⟨⟨⟨V, hV⟩, 𝟙 V, f, by simp⟩⟩

/-- The topology induced from the small pro-étale site. -/
noncomputable def indEtaleAffineTopology (R : Type u) [CommRing R] :
    GrothendieckTopology (IndEtaleAffineSite R) :=
  (indEtaleAffineInclusion R).inducedTopology (ProEt.topology (Spec (.of R)))

/-- The ind-étale affine subcategory is a dense subsite. -/
instance indEtaleAffineInclusion_denseSubsite (R : Type u) [CommRing R] :
    (indEtaleAffineInclusion R).IsDenseSubsite (indEtaleAffineTopology R)
      (ProEt.topology (Spec (.of R))) := by
  unfold indEtaleAffineTopology
  infer_instance

/-- Comparison for sheaves of sufficiently large types. This uses the
induced topology; an independent fpqc-cover characterization is. -/
noncomputable def indEtaleAffineSheafEquiv (R : Type u) [CommRing R] :
    Sheaf (indEtaleAffineTopology R) (Type (u + 1)) ≌
      Sheaf (ProEt.topology (Spec (.of R))) (Type (u + 1)) :=
  Functor.sheafInducedTopologyEquivOfIsCoverDense (indEtaleAffineInclusion R)
    (ProEt.topology (Spec (.of R))) (Type (u + 1))

end Ladic
