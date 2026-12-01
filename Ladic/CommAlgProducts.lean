/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CommAlgFilteredColimit
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- The underlying-type functor preserves the algebra limits. -/
instance commAlgForget_preservesLimits (R : Type u) [CommRing R] :
    PreservesLimits (forget (CommAlgCat.{u} R)) := by
  let G := (commAlgCatEquivUnder (CommRingCat.of R)).functor ⋙
    Under.forget (CommRingCat.of R) ⋙ forget CommRingCat
  haveI : PreservesLimits G := by dsimp [G]; infer_instance
  exact preservesLimits_of_natIso (show G ≅ forget (CommAlgCat R) from Iso.refl _)

/-- An algebra map that is an isomorphism on underlying types is an isomorphism. -/
instance commAlgForget_reflectsIsomorphisms (R : Type u) [CommRing R] :
    (forget (CommAlgCat.{u} R)).ReflectsIsomorphisms := by
  let G := (commAlgCatEquivUnder (CommRingCat.of R)).functor ⋙
    Under.forget (CommRingCat.of R) ⋙ forget CommRingCat
  haveI : G.ReflectsIsomorphisms := by dsimp [G]; infer_instance
  exact reflectsIsomorphisms_of_iso (show G ≅ forget (CommAlgCat R) from Iso.refl _)

/-- The ring product, with all evaluation algebra maps, is a categorical product. -/
noncomputable def commAlgPiFan_isLimit (R : Type u) [CommRing R]
    {K : Type u} (B : K → CommAlgCat.{u} R) :
    IsLimit (Fan.mk (CommAlgCat.of R (∀ k, B k))
      (fun k => CommAlgCat.ofHom (Pi.evalAlgHom R (fun k => B k) k))) := by
  refine Fan.IsLimit.mk _ (fun s => CommAlgCat.ofHom
    (AlgHom.pi (fun k => (s.proj k).hom))) (fun s k => ?_) ?_
  · rfl
  · intro s m hm
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    funext k
    exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (hm k)) x

/-- Comparison between the chosen categorical product and the ring product. -/
noncomputable def commAlgPiIso (R : Type u) [CommRing R]
    {K : Type u} (B : K → CommAlgCat.{u} R) :
    (∏ᶜ B) ≅ CommAlgCat.of R (∀ k, B k) :=
  (productIsProduct B).conePointUniqueUpToIso (commAlgPiFan_isLimit R B)

/-- Filtered colimits of commutative algebras preserve finite limits. -/
noncomputable instance commAlgFilteredColim_preservesFiniteLimits (R : Type u) [CommRing R]
    (J : Type u) [SmallCategory J] [IsFiltered J] :
    PreservesFiniteLimits (colim : (J ⥤ CommAlgCat.{u} R) ⥤ CommAlgCat.{u} R) :=
  inferInstance

end Ladic
