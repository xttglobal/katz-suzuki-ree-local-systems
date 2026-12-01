/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.OpenExtensionPushforwardComparison
public import Ladic.ShortExactKernelForward

/-! Forward action restricts to extension by zero through its Cartesian
open-restriction square. The mate counit law proves the compact-to-ordinary
square before any concrete coefficient elaboration. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

section Mate
variable {C D : Type*} [Category* C] [Category* D]
  (J : D ⥤ C) (R : C ⥤ D) (adj : J ⊣ R)
  (P : C ⥤ C) (Q : D ⥤ D) (e : P ⋙ R ≅ R ⋙ Q)

def mateRestrictedForward (M : C) (d : M ⟶ P.obj M) :
    J.obj (R.obj M) ⟶ P.obj (J.obj (R.obj M)) :=
  J.map (R.map d ≫ e.hom.app M) ≫
    ((mateEquiv adj adj).symm (TwoSquare.mk R P Q R e.inv)).app (R.obj M)

theorem mateRestrictedForward_counit (M : C) (d : M ⟶ P.obj M) :
    mateRestrictedForward J R adj P Q e M d ≫ P.map (adj.counit.app M) =
      adj.counit.app M ≫ d := by
  have hc := mateEquiv_counit_symm adj adj (TwoSquare.mk R P Q R e.inv) M
  change J.map (e.inv.app M) ≫ adj.counit.app (P.obj M) =
    ((mateEquiv adj adj).symm (TwoSquare.mk R P Q R e.inv)).app (R.obj M) ≫
      P.map (adj.counit.app M) at hc
  dsimp only [mateRestrictedForward]
  rw [Category.assoc, ← hc, ← Category.assoc, ← J.map_comp]
  simp only [Category.assoc, Iso.hom_inv_id_app, Functor.comp_obj, Category.comp_id]
  simpa only [Functor.comp_map, Functor.id_map] using adj.counit.naturality d
end Mate

universe u
variable (L : Type u) [CommRing L] [TopologicalSpace L] [IsTopologicalRing L]
  {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
  (a : U ≅ U) (b : X ≅ X) (h : a.hom ≫ j = j ≫ b.hom)

def coefficientOpenNativeRestrictedForward
    (M : SheafOfModules.{u+1} (largeCoefficientRing X L))
    (d : M ⟶ (largeCoefficientPushforward L b.hom).obj M) :
    (largeCoefficientOpenExtension L j).obj ((largeCoefficientOpenRestriction L j).obj M) ⟶
      (largeCoefficientPushforward L b.hom).obj
        ((largeCoefficientOpenExtension L j).obj ((largeCoefficientOpenRestriction L j).obj M)) :=
  mateRestrictedForward (largeCoefficientOpenExtension L j) (largeCoefficientOpenRestriction L j)
    (largeCoefficientOpenExtensionAdjunction L j)
    (largeCoefficientPushforward L b.hom) (largeCoefficientPushforward L a.hom)
    (largeCoefficientOpenRestrictionPushforwardIso L a.hom j j b.hom
      (IsPullback.of_horiz_isIso ⟨h⟩)) M d

theorem coefficientOpenNativeRestrictedForward_counit
    (M : SheafOfModules.{u+1} (largeCoefficientRing X L))
    (d : M ⟶ (largeCoefficientPushforward L b.hom).obj M) :
    coefficientOpenNativeRestrictedForward L j a b h M d ≫
      (largeCoefficientPushforward L b.hom).map
        ((largeCoefficientOpenExtensionAdjunction L j).counit.app M) =
    (largeCoefficientOpenExtensionAdjunction L j).counit.app M ≫ d :=
  mateRestrictedForward_counit (largeCoefficientOpenExtension L j)
    (largeCoefficientOpenRestriction L j) (largeCoefficientOpenExtensionAdjunction L j)
    (largeCoefficientPushforward L b.hom) (largeCoefficientPushforward L a.hom)
    (largeCoefficientOpenRestrictionPushforwardIso L a.hom j j b.hom
      (IsPullback.of_horiz_isIso ⟨h⟩)) M d

end Ladic
