/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IndEtaleSheafCriterion
public import Ladic.EtaleKanIndAlgebraCover

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- The affine Kan presheaf of an étale sheaf is already a sheaf for the
full induced pro-étale topology on ind-étale algebras. -/
theorem etaleKanIndAlgebra_isSheaf (R : Type u) [CommRing R]
    (S : Sheaf (smallEtaleTopology (Spec (.of R))) (Type (u + 1))) :
    Presieve.IsSheaf (indEtaleAlgebraTopology R) (etaleKanIndAlgebraPresheaf R S) :=
  indEtaleAlgebra_isSheaf_of_singleton_zariski R _
    (etaleKanIndAlgebra_faithfullyFlat_isSheafFor R S)
    (etaleKanIndAlgebra_zariski_isSheafFor R S)

/-- The Kan presheaf bundled as a sheaf, with no alteration of its
section types or restriction maps. -/
noncomputable def etaleKanIndAlgebraSheaf (R : Type u) [CommRing R]
    (S : Sheaf (smallEtaleTopology (Spec (.of R))) (Type (u + 1))) :
    Sheaf (indEtaleAlgebraTopology R) (Type (u + 1)) :=
  ⟨etaleKanIndAlgebraPresheaf R S,
    (isSheaf_iff_isSheaf_of_type _ _).mpr (etaleKanIndAlgebra_isSheaf R S)⟩

/-- The resulting sheaf on the small pro-étale site, via the proved
affine-site equivalence. Identification with inverse image is a further
comparison theorem. -/
noncomputable def etaleKanProetaleSheaf (R : Type u) [CommRing R]
    (S : Sheaf (smallEtaleTopology (Spec (.of R))) (Type (u + 1))) :
    Sheaf (ProEt.topology (Spec (.of R))) (Type (u + 1)) :=
  (indEtaleAlgebraSheafEquiv R).functor.obj (etaleKanIndAlgebraSheaf R S)

end Ladic
