/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtaleNeighborhoods
public import Ladic.CommAlgFinitePresentable
public import Mathlib.CategoryTheory.Filtered.Final

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- The stages of an étale algebra cocone, as neighborhoods of its
target. The functor retains the specified structure maps. -/
def etalePresentationToNeighborhood (R : Type u) [CommRing R]
    {J : Type u} [SmallCategory J] {F : J ⥤ EtaleAlgebra R}
    (c : Cocone (F ⋙ etaleAlgebraInclusion R)) :
    J ⥤ CostructuredArrow (etaleAlgebraInclusion R) c.pt :=
  F.toCostructuredArrow (etaleAlgebraInclusion R) c.pt c.ι.app
    (fun f => c.w f)

/-- Any filtered étale presentation is final in the full category of
étale neighborhoods of its colimit. -/
theorem etalePresentationToNeighborhood_final (R : Type u) [CommRing R]
    {J : Type u} [SmallCategory J] [IsFiltered J] {F : J ⥤ EtaleAlgebra R}
    (c : Cocone (F ⋙ etaleAlgebraInclusion R)) (hc : IsColimit c) :
    (etalePresentationToNeighborhood R c).Final := by
  apply Functor.final_of_exists_of_isFiltered
  · intro N
    haveI : Algebra.Etale R N.left.obj := N.left.property
    haveI : IsFinitelyPresentable.{u} ((etaleAlgebraInclusion R).obj N.left) :=
      commAlg_isFinitelyPresentable R N.left.obj
    obtain ⟨j, f, hf⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc N.hom
    exact ⟨j, ⟨CostructuredArrow.homMk (ObjectProperty.homMk f) hf⟩⟩
  · intro N i s s'
    haveI : Algebra.Etale R N.left.obj := N.left.property
    haveI : IsFinitelyPresentable.{u} N.left.obj := commAlg_isFinitelyPresentable R N.left.obj
    have heq : s.left.hom ≫ c.ι.app i = s'.left.hom ≫ c.ι.app i :=
      (CostructuredArrow.w s).trans (CostructuredArrow.w s').symm
    obtain ⟨j, t, ht⟩ := (Types.FilteredColimit.isColimit_eq_iff'
      (isColimitOfPreserves (coyoneda.obj (.op N.left.obj)) hc)
      s.left.hom s'.left.hom).mp heq
    refine ⟨j, t, ?_⟩
    apply CostructuredArrow.hom_ext
    apply ObjectProperty.hom_ext
    exact ht

end Ladic
