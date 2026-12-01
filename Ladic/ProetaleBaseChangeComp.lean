/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleBaseChange

@[expose] public section
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)

instance proetaleBaseChangeComp_continuous :
    (proetaleBaseChange g ⋙ proetaleBaseChange f).IsContinuous
      (ProEt.topology Z) (ProEt.topology X) :=
  Functor.isContinuous_comp _ _ _ (ProEt.topology Y) _

noncomputable def proetaleBaseChangeCompIso :
    proetaleBaseChange (f ≫ g) ≅ proetaleBaseChange g ⋙ proetaleBaseChange f :=
  MorphismProperty.Over.pullbackComp f g

theorem proetaleBaseChangeCompIso_fst_fst (U : Z.ProEt) :
    ((proetaleBaseChangeCompIso f g).hom.app U).left ≫
      pullback.fst (pullback.snd U.hom g) f ≫ pullback.fst U.hom g =
        pullback.fst U.hom (f ≫ g) :=
  MorphismProperty.Over.pullbackComp_left_fst_fst f g U
end Ladic
