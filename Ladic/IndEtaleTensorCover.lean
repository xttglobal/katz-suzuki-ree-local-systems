/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IndEtaleAlgebraScalarChange
public import Ladic.ScalarExtensionPushout
public import Ladic.IndEtaleAlgebraPushout

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Tensor with an ind-étale base extension, as an endofunctor. -/
noncomputable def indEtaleTensor (R B : Type u)
    [CommRing R] [CommRing B] [Algebra R B] (hB : IsIndEtale R B) :
    IndEtaleAlgebra R ⥤ IndEtaleAlgebra R :=
  indEtaleAlgebraBaseChange R B ⋙ indEtaleAlgebraRestrict R B hB

/-- The map A → B ⊗[R] A. -/
noncomputable def indEtaleTensorUnit (R B : Type u)
    [CommRing R] [CommRing B] [Algebra R B] (hB : IsIndEtale R B) :
    𝟭 (IndEtaleAlgebra R) ⟶ indEtaleTensor R B hB where
  app A := ObjectProperty.homMk ((commAlgBaseChangeAdjunction R B).unit.app A.obj)
  naturality := by
    intro X Y f
    apply ObjectProperty.hom_ext
    exact (commAlgBaseChangeAdjunction R B).unit.naturality f.hom

/-- The two tensor arrows give the self-overlap in the affine site. -/
theorem indEtaleTensorUnit_isPullback (R B : Type u)
    [CommRing R] [CommRing B] [Algebra R B] (hB : IsIndEtale R B)
    (A : IndEtaleAlgebra R) :
    IsPullback
      ((indEtaleTensorUnit R B hB).app ((indEtaleTensor R B hB).obj A)).op
      ((indEtaleTensor R B hB).map ((indEtaleTensorUnit R B hB).app A)).op
      ((indEtaleTensorUnit R B hB).app A).op
      ((indEtaleTensorUnit R B hB).app A).op := by
  apply IsPullback.of_map_of_faithful (indEtaleAlgebraSpec R)
  exact (indEtaleAlgebraSpec_isPullback R _ _ _ _
    (commAlgScalarUnit_self_isPushout R B A.obj)).flip

/-- If R → B is faithfully flat, each tensor unit is faithfully flat. -/
theorem indEtaleTensorUnit_faithfullyFlat (R B : Type u)
    [CommRing R] [CommRing B] [Algebra R B] (hB : IsIndEtale R B)
    (hf : (algebraMap R B).FaithfullyFlat) (A : IndEtaleAlgebra R) :
    ((indEtaleTensorUnit R B hB).app A).hom.hom.toRingHom.FaithfullyFlat := by
  have h := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap R B))).mpr hf
  have hp := (Scheme.Spec.map_isPullback
    ((forget₂ (CommAlgCat R) CommRingCat).map_isPushout
      (commAlgScalarUnit_isPushout R B A.obj)).op)
  apply (flat_and_surjective_SpecMap_iff
    (CommRingCat.ofHom ((indEtaleTensorUnit R B hB).app A).hom.hom.toRingHom)).mp
  exact ⟨MorphismProperty.of_isPullback hp h.1, MorphismProperty.of_isPullback hp h.2⟩

end Ladic
