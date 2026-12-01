/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleCartesianRestriction

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Restriction of a set-valued sheaf to a weakly étale covering scheme. -/
noncomputable def proetaleSetRestriction {X Y : Scheme.{u}} (f : X ⟶ Y) [WeaklyEtale f] :
    Sheaf (ProEt.topology Y) (Type (u + 1)) ⥤
      Sheaf (ProEt.topology X) (Type (u + 1)) :=
  (proetaleCompose f).sheafPushforwardContinuous (Type (u + 1)) _ _

/-- Associativity of composition in the small pro-étale categories. -/
noncomputable def proetaleComposeCompIso {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) [WeaklyEtale f] [WeaklyEtale g] :
    proetaleCompose f ⋙ proetaleCompose g ≅ proetaleCompose (f ≫ g) :=
  NatIso.ofComponents (fun U => MorphismProperty.Over.isoMk (Iso.refl U.left) (by
    change 𝟙 _ ≫ (U.hom ≫ (f ≫ g)) = (U.hom ≫ f) ≫ g
    rw [Category.id_comp, Category.assoc])) (by
      intro U V h
      apply MorphismProperty.Over.Hom.ext
      change h.left ≫ 𝟙 _ = 𝟙 _ ≫ h.left
      simp)

/-- Restriction to covering schemes composes canonically. -/
noncomputable def proetaleSetRestrictionCompIso {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) [WeaklyEtale f] [WeaklyEtale g] :
    proetaleSetRestriction g ⋙ proetaleSetRestriction f ≅
      proetaleSetRestriction (f ≫ g) :=
  Functor.sheafPushforwardContinuousComp' (proetaleComposeCompIso f g)
    (Type (u + 1)) (ProEt.topology X) (ProEt.topology Y) (ProEt.topology Z)

/-- Equal structure maps give the same restriction up to isomorphism. -/
noncomputable def proetaleSetRestrictionCongr {X Y : Scheme.{u}}
    (f g : X ⟶ Y) [WeaklyEtale f] [WeaklyEtale g] (h : f = g) :
    proetaleSetRestriction f ≅ proetaleSetRestriction g := by
  subst g
  exact Iso.refl _

end Ladic
