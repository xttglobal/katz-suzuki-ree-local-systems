/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleSliceEquivalence
public import Ladic.ProetaleBaseChange

@[expose] public section

/-! The site square for restriction to a weakly étale Cartesian base change. -/
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
variable {X Y V W : Scheme.{u}}

def proetaleCompose (j : V ⟶ Y) [WeaklyEtale j] : V.ProEt ⥤ Y.ProEt :=
  proetaleSliceInverse (ProEt.mk j) ⋙ Over.forget (ProEt.mk j)

instance proetaleCompose_continuous (j : V ⟶ Y) [WeaklyEtale j] :
    (proetaleCompose j).IsContinuous (ProEt.topology V) (ProEt.topology Y) := by
  letI : (proetaleSliceInverse (ProEt.mk j)).IsContinuous (ProEt.topology V)
      ((ProEt.topology Y).over (ProEt.mk j)) := proetaleSliceInverse_continuous (ProEt.mk j)
  exact Functor.isContinuous_comp _ _ _ ((ProEt.topology Y).over (ProEt.mk j)) _

variable (g : W ⟶ V) (j' : W ⟶ X) (j : V ⟶ Y) (f : X ⟶ Y)
  (h : IsPullback g j' j f)

noncomputable def proetaleCartesianRestrictionObjIso (A : V.ProEt) :
    pullback A.hom g ≅ pullback (A.hom ≫ j) f :=
  ((IsPullback.of_hasPullback A.hom g).paste_vert h).isoPullback

@[reassoc (attr := simp)]
theorem proetaleCartesianRestrictionObjIso_fst (A : V.ProEt) :
    (proetaleCartesianRestrictionObjIso g j' j f h A).hom ≫
      pullback.fst (A.hom ≫ j) f = pullback.fst A.hom g :=
  ((IsPullback.of_hasPullback A.hom g).paste_vert h).isoPullback_hom_fst

@[reassoc (attr := simp)]
theorem proetaleCartesianRestrictionObjIso_snd (A : V.ProEt) :
    (proetaleCartesianRestrictionObjIso g j' j f h A).hom ≫
      pullback.snd (A.hom ≫ j) f = pullback.snd A.hom g ≫ j' :=
  ((IsPullback.of_hasPullback A.hom g).paste_vert h).isoPullback_hom_snd

variable [WeaklyEtale j] [WeaklyEtale j']

noncomputable def proetaleCartesianRestrictionIso :
    proetaleBaseChange g ⋙ proetaleCompose j' ≅
      proetaleCompose j ⋙ proetaleBaseChange f :=
  NatIso.ofComponents (fun A => MorphismProperty.Over.isoMk
    (proetaleCartesianRestrictionObjIso g j' j f h A)
    (proetaleCartesianRestrictionObjIso_snd g j' j f h A)) (by
      intro A B k
      apply MorphismProperty.Over.Hom.ext
      apply pullback.hom_ext
      · change ((proetaleBaseChange g).map k).left ≫
            (proetaleCartesianRestrictionObjIso g j' j f h B).hom ≫
              pullback.fst (B.hom ≫ j) f =
          (proetaleCartesianRestrictionObjIso g j' j f h A).hom ≫
            ((proetaleBaseChange f).map ((proetaleCompose j).map k)).left ≫
              pullback.fst (B.hom ≫ j) f
        simp [proetaleBaseChange, MorphismProperty.Over.pullback, proetaleCompose,
          proetaleSliceInverse]
      · change ((proetaleBaseChange g).map k).left ≫
            (proetaleCartesianRestrictionObjIso g j' j f h B).hom ≫
              pullback.snd (B.hom ≫ j) f =
          (proetaleCartesianRestrictionObjIso g j' j f h A).hom ≫
            ((proetaleBaseChange f).map ((proetaleCompose j).map k)).left ≫
              pullback.snd (B.hom ≫ j) f
        simp [proetaleBaseChange, MorphismProperty.Over.pullback, proetaleCompose,
          proetaleSliceInverse])
end Ladic
