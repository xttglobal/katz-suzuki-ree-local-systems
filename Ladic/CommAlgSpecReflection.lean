/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CommAlgSpecLimit
public import Ladic.CommAlgConnectedReflection

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

instance commAlgSpecOver_full (R : Type u) [CommRing R] :
    (commAlgSpecOver R).Full := by
  unfold commAlgSpecOver
  infer_instance

instance commAlgSpecOver_faithful (R : Type u) [CommRing R] :
    (commAlgSpecOver R).Faithful := by
  unfold commAlgSpecOver
  infer_instance

/-- An affine morphism over Spec(R) gives its R-algebra map. -/
noncomputable def commAlgHomOfSpec (R : Type u) [CommRing R]
    {A B : CommAlgCat.{u} R}
    (f : ((commAlgSpecOver R).obj (.op B)).left ⟶
      ((commAlgSpecOver R).obj (.op A)).left)
    (w : f ≫ ((commAlgSpecOver R).obj (.op A)).hom =
      ((commAlgSpecOver R).obj (.op B)).hom) : A ⟶ B :=
  ((commAlgSpecOver R).preimage (Over.homMk f w)).unop

@[simp]
theorem commAlgHomOfSpec_map (R : Type u) [CommRing R]
    {A B : CommAlgCat.{u} R}
    (f : ((commAlgSpecOver R).obj (.op B)).left ⟶
      ((commAlgSpecOver R).obj (.op A)).left)
    (w : f ≫ ((commAlgSpecOver R).obj (.op A)).hom =
      ((commAlgSpecOver R).obj (.op B)).hom) :
    ((commAlgSpecOver R).map (commAlgHomOfSpec R f w).op).left = f :=
  congrArg Over.Hom.left ((commAlgSpecOver R).map_preimage (Over.homMk f w))

/-- A pullback of the affine spectra detects an algebraic pushout. -/
theorem commAlg_isPushout_of_spec (R : Type u) [CommRing R]
    {A B C D : CommAlgCat.{u} R} (f : A ⟶ B) (g : A ⟶ C)
    (i : B ⟶ D) (j : C ⟶ D)
    (h : IsPullback (Scheme.Spec.map (CommRingCat.ofHom j.hom.toRingHom).op)
      (Scheme.Spec.map (CommRingCat.ofHom i.hom.toRingHom).op)
      (Scheme.Spec.map (CommRingCat.ofHom g.hom.toRingHom).op)
      (Scheme.Spec.map (CommRingCat.ofHom f.hom.toRingHom).op)) :
    IsPushout f g i j := by
  apply IsPushout.of_map_of_faithful (forget₂ (CommAlgCat R) CommRingCat)
  exact (IsPullback.of_map_of_faithful Scheme.Spec h).unop

end Ladic
