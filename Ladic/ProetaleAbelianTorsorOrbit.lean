/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ProetaleGmTorsorOrbit
import Ladic.AbelianSheafHomDescent

/-! The local orbit trivialization of any abelian torsor on the same
covering scheme. Both the group and carrier are restricted. -/
noncomputable section
namespace Ladic
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
variable {X : Scheme.{u}} {F : Sheaf (ProEt.topology X) Ab.{u+1}}
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def abelianTorsorCoverSection (P : AbelianSheafTorsor F)
    (U : X.ProEt) (p : P.carrier.obj.obj (op U)) (V : U.left.ProEtᵒᵖ) :
    P.carrier.obj.obj ((proetaleCompose U.hom).op.obj V) :=
  P.carrier.obj.map (proetaleToCover U V.unop).op p

theorem abelianTorsorCoverSection_naturality (P : AbelianSheafTorsor F)
    (U : X.ProEt) (p : P.carrier.obj.obj (op U))
    {V W : U.left.ProEtᵒᵖ} (f : V ⟶ W) :
    P.carrier.obj.map ((proetaleCompose U.hom).op.map f)
      (abelianTorsorCoverSection P U p V) = abelianTorsorCoverSection P U p W := by
  change P.carrier.obj.map ((proetaleCompose U.hom).map f.unop).op
    (P.carrier.obj.map (proetaleToCover U V.unop).op p) =
      P.carrier.obj.map (proetaleToCover U W.unop).op p
  rw [← Functor.map_comp_apply]
  exact congrArg (fun q => P.carrier.obj.map q.op p) (proetaleToCover_naturality U f.unop)

def proetaleAbelianTorsorOrbitHom (P : AbelianSheafTorsor F)
    (U : X.ProEt) (p : P.carrier.obj.obj (op U)) :
    (proetaleSetRestriction U.hom).obj ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology X)).obj F) ⟶
      (proetaleSetRestriction U.hom).obj P.carrier where
  hom := {
    app V := ↾fun a => P.act a (abelianTorsorCoverSection P U p V)
    naturality := by
      intro V W f
      apply ConcreteCategory.ext_apply
      intro a
      change P.act (F.obj.map ((proetaleCompose U.hom).op.map f) a)
          (abelianTorsorCoverSection P U p W) =
        P.carrier.obj.map ((proetaleCompose U.hom).op.map f)
          (P.act a (abelianTorsorCoverSection P U p V))
      rw [P.act_naturality, abelianTorsorCoverSection_naturality] }

def proetaleAbelianTorsorOrbitIso (P : AbelianSheafTorsor F)
    (U : X.ProEt) (p : P.carrier.obj.obj (op U)) :
    (proetaleSetRestriction U.hom).obj ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology X)).obj F) ≅
      (proetaleSetRestriction U.hom).obj P.carrier := by
  let f := proetaleAbelianTorsorOrbitHom P U p
  haveI (V : U.left.ProEtᵒᵖ) : IsIso (f.hom.app V) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    constructor
    · exact P.act_injective (abelianTorsorCoverSection P U p V)
    · intro q
      obtain ⟨a, ha, _⟩ := P.existsUnique_act (abelianTorsorCoverSection P U p V) q
      exact ⟨a, ha⟩
  haveI : IsIso ((sheafToPresheaf (ProEt.topology U.left) (Type (u+1))).map f) := by
    change IsIso f.hom
    exact NatIso.isIso_of_isIso_app _
  haveI : IsIso f := isIso_of_reflects_iso f
    (sheafToPresheaf (ProEt.topology U.left) (Type (u+1)))
  exact asIso f

end Ladic
