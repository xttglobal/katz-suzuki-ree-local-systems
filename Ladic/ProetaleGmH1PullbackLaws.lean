/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ExtOneCoefficientPullback
public import Ladic.ProetaleGmPullbackCoherence
public import Ladic.ProetaleIntegerPullbackCoherence

/-! Identity and composition for the Ext-induced structural Gm H¹
pullback on arbitrary schemes, including the proper auxiliary curve. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open AlgebraicGeometry AlgebraicGeometry.Scheme
attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem proetaleGmH1Pullback_eq_extOneCoefficientPullback
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    (x : Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup Y) 1) :
    proetaleGmCohomologyPullback f 1 x =
      extOneCoefficientPullback (proetaleAbInverseImage f)
        (proetaleAbInverseImageIntegerIso f).inv (proetaleGmInverseImageMap f) x := rfl

theorem proetaleGmH1Pullback_id (X : Scheme.{u})
    (x : Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup X) 1) :
    proetaleGmCohomologyPullback (𝟙 X) 1 x = x := by
  rw [proetaleGmH1Pullback_eq_extOneCoefficientPullback]
  exact (extOneCoefficientPullback_naturality
    (proetaleAbInverseImage (𝟙 X)) (𝟭 _) (proetaleAbInverseImageIdIso X).hom
    (proetaleAbInverseImageIntegerIso (𝟙 X)).inv (proetaleGmInverseImageMap (𝟙 X))
    (𝟙 _) (𝟙 _) (proetaleIntegerInverseImage_inv_id X)
    (by simpa only [Category.comp_id] using proetaleGmInverseImageMap_id X) x).trans
      (extOneCoefficientPullback_id x)

theorem proetaleGmH1Pullback_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup Z) 1) :
    proetaleGmCohomologyPullback (f ≫ g) 1 x =
      proetaleGmCohomologyPullback f 1 (proetaleGmCohomologyPullback g 1 x) := by
  let F := proetaleAbInverseImage g
  let G := proetaleAbInverseImage f
  let jF := (proetaleAbInverseImageIntegerIso g).inv
  let jG := (proetaleAbInverseImageIntegerIso f).inv
  let cF := proetaleGmInverseImageMap g
  let cG := proetaleGmInverseImageMap f
  have h := extOneCoefficientPullback_naturality
    (F ⋙ G) (proetaleAbInverseImage (f ≫ g))
    (proetaleAbInverseImageCompIso f g).hom
    (jG ≫ G.map jF) (G.map cF ≫ cG)
    (proetaleAbInverseImageIntegerIso (f ≫ g)).inv (proetaleGmInverseImageMap (f ≫ g))
    (by simpa only [Category.assoc] using proetaleIntegerInverseImage_inv_comp f g)
    (proetaleGmInverseImageMap_comp f g) x
  exact h.symm.trans (extOneCoefficientPullback_comp F G jF cF jG cG x).symm

end Ladic
