/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IndEtaleAlgebraBasic
public import Ladic.CommAlgSpecReflection
public import Mathlib.AlgebraicGeometry.Sites.Proetale
import Ladic.IndEtaleWeaklyEtale
import Ladic.WeaklyEtaleCancellation

/-! Relative spectra and affine Cartesian squares, independent of
cover-density and neighborhood-coreflection proofs. All declarations are
moved verbatim from IndEtaleAlgebraSpec and re-exported there. -/

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Relative spectrum with its weakly étale structure map. -/
noncomputable def indEtaleAlgebraSpec (R : Type u) [CommRing R] :
    (IndEtaleAlgebra R)ᵒᵖ ⥤ (Spec (.of R)).ProEt :=
  MorphismProperty.Comma.lift ((indEtaleAlgebraInclusion R).op ⋙ commAlgSpecOver R)
    (fun A => by
      haveI := indEtale_weaklyEtale R A.unop.obj A.unop.property
      exact (weaklyEtale_spec_iff _).mpr
        ((ringHomWeaklyEtale_algebraMap_iff R A.unop.obj).mpr inferInstance))
    (fun _ => trivial) (fun _ => trivial)

instance indEtaleAlgebraSpec_full (R : Type u) [CommRing R] :
    (indEtaleAlgebraSpec R).Full := by
  haveI : (indEtaleAlgebraInclusion R).Full := by
    unfold indEtaleAlgebraInclusion
    infer_instance
  haveI := commAlgSpecOver_full R
  exact Functor.Full.of_comp_faithful_iso
    (show indEtaleAlgebraSpec R ⋙ ProEt.forget _ ≅
      (indEtaleAlgebraInclusion R).op ⋙ commAlgSpecOver R from Iso.refl _)

instance indEtaleAlgebraSpec_faithful (R : Type u) [CommRing R] :
    (indEtaleAlgebraSpec R).Faithful := by
  haveI : (indEtaleAlgebraInclusion R).Faithful := by
    unfold indEtaleAlgebraInclusion
    infer_instance
  haveI := commAlgSpecOver_faithful R
  exact Functor.Faithful.of_comp_iso
    (show indEtaleAlgebraSpec R ⋙ ProEt.forget _ ≅
      (indEtaleAlgebraInclusion R).op ⋙ commAlgSpecOver R from Iso.refl _)

/-- Algebraic pushouts give the pairwise pullbacks in the small site. -/
theorem indEtaleAlgebraSpec_isPullback (R : Type u) [CommRing R]
    {A B C D : IndEtaleAlgebra R} (f : A ⟶ B) (g : A ⟶ C)
    (i : B ⟶ D) (j : C ⟶ D) (h : IsPushout f.hom g.hom i.hom j.hom) :
    IsPullback ((indEtaleAlgebraSpec R).map j.op) ((indEtaleAlgebraSpec R).map i.op)
      ((indEtaleAlgebraSpec R).map g.op) ((indEtaleAlgebraSpec R).map f.op) := by
  apply IsPullback.of_map_of_faithful (ProEt.forget _)
  apply IsPullback.of_map_of_faithful (Over.forget _)
  exact Scheme.Spec.map_isPullback
    ((forget₂ (CommAlgCat R) CommRingCat).map_isPushout h).op

end Ladic
