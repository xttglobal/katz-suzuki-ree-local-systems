/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.RingTheory.Etale.Basic

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (R : Type u) [CommRing R]
  {J : Type u} [SmallCategory J] (F : J ⥤ CommAlgCat.{u} R)

/-- Colimits of formally unramified commutative algebras are formally unramified. -/
theorem formallyUnramified_colimit [∀ j, Algebra.FormallyUnramified R (F.obj j)] :
    Algebra.FormallyUnramified R ↑(colimit F) := by
  apply Algebra.FormallyUnramified.iff_comp_injective.mpr
  intro B _ _ I hI g₁ g₂ h
  suffices CommAlgCat.ofHom g₁ = CommAlgCat.ofHom g₂ by
    exact congrArg CommAlgCat.Hom.hom this
  apply colimit.hom_ext
  intro j
  apply CommAlgCat.hom_ext
  apply Algebra.FormallyUnramified.comp_injective I hI
  ext x
  exact DFunLike.congr_fun h ((colimit.ι F j) x)

/-- Unique infinitesimal lifts commute with arbitrary small algebra colimits. -/
theorem formallyEtale_colimit [∀ j, Algebra.FormallyEtale R (F.obj j)] :
    Algebra.FormallyEtale R ↑(colimit F) := by
  classical
  haveI := formallyUnramified_colimit R F
  apply Algebra.FormallyEtale.iff_comp_bijective.mpr
  intro B _ _ I hI
  refine ⟨Algebra.FormallyUnramified.comp_injective I hI, ?_⟩
  intro f
  choose g hg using fun j =>
    (Algebra.FormallyEtale.comp_bijective R (F.obj j) I hI).surjective
      (f.comp (colimit.ι F j).hom)
  let c : Cocone F := {
    pt := CommAlgCat.of R B
    ι := {
      app := fun j => CommAlgCat.ofHom (g j)
      naturality := by
        intro i j a
        apply CommAlgCat.hom_ext
        apply Algebra.FormallyUnramified.comp_injective I hI
        ext x
        change (Ideal.Quotient.mkₐ R I) (g j (F.map a x)) = (Ideal.Quotient.mkₐ R I) (g i x)
        exact (DFunLike.congr_fun (hg j) (F.map a x)).trans
          ((congrArg f (ConcreteCategory.congr_hom (colimit.w F a) x)).trans
            (DFunLike.congr_fun (hg i) x).symm) } }
  refine ⟨(colimit.desc F c).hom, ?_⟩
  suffices colimit.desc F c ≫ CommAlgCat.ofHom (Ideal.Quotient.mkₐ R I) = CommAlgCat.ofHom f by
    exact congrArg CommAlgCat.Hom.hom this
  apply colimit.hom_ext
  intro j
  rw [colimit.ι_desc_assoc]
  exact CommAlgCat.hom_ext (hg j)

end Ladic
