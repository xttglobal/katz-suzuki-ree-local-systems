/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AbelianSheafTorsor
public import Ladic.ProetaleStructuralUnitsClassical
public import Ladic.ProetaleSetRestriction

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme.{u}}

/-- The canonical map from an object over a covering scheme to that cover. -/
def proetaleToCover (U : X.ProEt) (V : U.left.ProEt) :
    (proetaleCompose U.hom).obj V ⟶ U :=
  MorphismProperty.Over.homMk V.hom

theorem proetaleToCover_naturality (U : X.ProEt) {V W : U.left.ProEt} (f : V ⟶ W) :
    (proetaleCompose U.hom).map f ≫ proetaleToCover U W = proetaleToCover U V := by
  apply MorphismProperty.Over.Hom.ext
  exact MorphismProperty.Over.w f

/-- A section of a Gm torsor on a cover restricts naturally over every object of
that covering scheme's pro-etale site. -/
def gmTorsorCoverSection
    (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup X))
    (U : X.ProEt) (p : P.carrier.obj.obj (op U)) (V : U.left.ProEtᵒᵖ) :
    P.carrier.obj.obj ((proetaleCompose U.hom).op.obj V) :=
  P.carrier.obj.map (proetaleToCover U V.unop).op p

theorem gmTorsorCoverSection_naturality
    (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup X))
    (U : X.ProEt) (p : P.carrier.obj.obj (op U))
    {V W : U.left.ProEtᵒᵖ} (f : V ⟶ W) :
    P.carrier.obj.map ((proetaleCompose U.hom).op.map f)
      (gmTorsorCoverSection P U p V) = gmTorsorCoverSection P U p W := by
  change P.carrier.obj.map ((proetaleCompose U.hom).map f.unop).op
    (P.carrier.obj.map (proetaleToCover U V.unop).op p) =
      P.carrier.obj.map (proetaleToCover U W.unop).op p
  rw [← Functor.map_comp_apply]
  exact congrArg (fun q => P.carrier.obj.map q.op p) (proetaleToCover_naturality U f.unop)

/-- The local orbit morphism uses regular unit sections, whose restriction along
a covering scheme is definitionally the same structural group. -/
def proetaleGmTorsorOrbitHom
    (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup X))
    (U : X.ProEt) (p : P.carrier.obj.obj (op U)) :
    proetaleStructuralUnitsSet U.left ⟶ (proetaleSetRestriction U.hom).obj P.carrier where
  hom := {
    app V := ↾fun a => P.act a (gmTorsorCoverSection P U p V)
    naturality := by
      intro V W f
      apply ConcreteCategory.ext_apply
      intro a
      change P.act ((largeProetaleMultiplicativeGroup X).obj.map
          ((proetaleCompose U.hom).op.map f) a) (gmTorsorCoverSection P U p W) =
        P.carrier.obj.map ((proetaleCompose U.hom).op.map f)
          (P.act a (gmTorsorCoverSection P U p V))
      rw [P.act_naturality, gmTorsorCoverSection_naturality] }

/-- A local section trivializes the Gm torsor on the covering scheme. -/
def proetaleGmTorsorOrbitIso
    (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup X))
    (U : X.ProEt) (p : P.carrier.obj.obj (op U)) :
    proetaleStructuralUnitsSet U.left ≅ (proetaleSetRestriction U.hom).obj P.carrier := by
  let f := proetaleGmTorsorOrbitHom P U p
  haveI (V : U.left.ProEtᵒᵖ) : IsIso (f.hom.app V) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    constructor
    · exact P.act_injective (gmTorsorCoverSection P U p V)
    · intro q
      obtain ⟨a, ha, _⟩ := P.existsUnique_act (gmTorsorCoverSection P U p V) q
      exact ⟨a, ha⟩
  haveI : IsIso ((sheafToPresheaf (ProEt.topology U.left) (Type (u + 1))).map f) := by
    change IsIso f.hom
    exact NatIso.isIso_of_isIso_app _
  haveI : IsIso f := isIso_of_reflects_iso f
    (sheafToPresheaf (ProEt.topology U.left) (Type (u + 1)))
  exact asIso f

end Ladic
