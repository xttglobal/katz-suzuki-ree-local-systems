/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ExtOneCoefficientPullback
public import Ladic.EllAdicPullbackCoherence
public import Ladic.EllAdicCohomologyPullback
public import Ladic.ProetaleIntegerPullbackCoherence

/-! Identity and composition for the Ext-induced ell-adic H¹ pullback on
arbitrary schemes, including the proper auxiliary curve. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open AlgebraicGeometry AlgebraicGeometry.Scheme
attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (p : ℕ) [Fact p.Prime]

theorem ellAdicHOnePullback_eq_extOneCoefficientPullback
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    (x : Y.EllAdicCohomology p 1) :
    ellAdicCohomologyPullback f p 1 x =
      extOneCoefficientPullback (proetaleAbInverseImage f)
        (proetaleAbInverseImageIntegerIso f).inv (ellAdicInverseImageMap f p) x := rfl

theorem ellAdicHOnePullback_id (X : Scheme.{u})
    (x : X.EllAdicCohomology p 1) :
    ellAdicCohomologyPullback (𝟙 X) p 1 x = x := by
  rw [ellAdicHOnePullback_eq_extOneCoefficientPullback]
  exact (extOneCoefficientPullback_naturality
    (proetaleAbInverseImage (𝟙 X)) (𝟭 _) (proetaleAbInverseImageIdIso X).hom
    (proetaleAbInverseImageIntegerIso (𝟙 X)).inv (ellAdicInverseImageMap (𝟙 X) p)
    (𝟙 _) (𝟙 _) (proetaleIntegerInverseImage_inv_id X)
    (by simpa only [Category.comp_id] using ellAdicInverseImageMap_id p X) x).trans
      (extOneCoefficientPullback_id x)

theorem ellAdicHOnePullback_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : Z.EllAdicCohomology p 1) :
    ellAdicCohomologyPullback (f ≫ g) p 1 x =
      ellAdicCohomologyPullback f p 1 (ellAdicCohomologyPullback g p 1 x) := by
  let F := proetaleAbInverseImage g
  let G := proetaleAbInverseImage f
  let jF := (proetaleAbInverseImageIntegerIso g).inv
  let jG := (proetaleAbInverseImageIntegerIso f).inv
  let cF := ellAdicInverseImageMap g p
  let cG := ellAdicInverseImageMap f p
  have h := extOneCoefficientPullback_naturality
    (F ⋙ G) (proetaleAbInverseImage (f ≫ g))
    (proetaleAbInverseImageCompIso f g).hom
    (jG ≫ G.map jF) (G.map cF ≫ cG)
    (proetaleAbInverseImageIntegerIso (f ≫ g)).inv (ellAdicInverseImageMap (f ≫ g) p)
    (by simpa only [Category.assoc] using proetaleIntegerInverseImage_inv_comp f g)
    (ellAdicInverseImageMap_comp p f g) x
  exact h.symm.trans (extOneCoefficientPullback_comp F G jF cF jG cG x).symm

end Ladic
