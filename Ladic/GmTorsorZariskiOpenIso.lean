/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Ladic.GmTorsorZariskiOpenSections

/-! Compatibility of the constructed scheme module with open restriction.
All section maps come from geometric restriction. -/

@[expose] public noncomputable section
universe u v w t s
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Restrictions of a module presheaf commute around a square. Keeping
the category abstract avoids expansion of the geometric objects while
assembling the two contravariant compositions. -/
theorem modulePresheaf_restriction_square
    {C : Type t} [Category.{s} C] {R : Cᵒᵖ ⥤ RingCat.{v}}
    (M : PresheafOfModules.{w} R) {A B D E : C}
    (a : A ⟶ B) (b : B ⟶ E) (c : A ⟶ D) (d : D ⟶ E)
    (h : a ≫ b = c ≫ d) (x : M.obj (op E)) :
    M.map c.op (M.map d.op x) = M.map a.op (M.map b.op x) :=
  (M.map_comp_apply d.op c.op x).symm.trans
    ((M.congr_map_apply (congrArg Quiver.Hom.op h.symm) x).trans
      (M.map_comp_apply b.op a.op x))

variable {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
  (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup X))

/-- Naturality of the image-open restriction on associated-line
sections, deduced from the square in the pro-etale site. -/
theorem gmTorsorZariskiOpen_image_map {V W : Y.Opens} (f : V ⟶ W)
    (y : (proetaleTorsorAssociatedLine X P).val.obj
      (op (ProEt.mk (j ''ᵁ W).ι))) :
    (proetaleTorsorAssociatedLine X P).val.map
        (openImmersionProetaleImageIso j V).hom.op
        ((proetaleTorsorAssociatedLine X P).val.map
          ((opensToProetale X).map (j.opensFunctor.map f)).op y) =
      (proetaleTorsorAssociatedLine X P).val.map
        ((proetaleCompose j).map ((opensToProetale Y).map f)).op
        ((proetaleTorsorAssociatedLine X P).val.map
          (openImmersionProetaleImageIso j W).hom.op y) := by
  exact modulePresheaf_restriction_square
    (proetaleTorsorAssociatedLine X P).val
    ((proetaleCompose j).map ((opensToProetale Y).map f))
    (openImmersionProetaleImageIso j W).hom
    (openImmersionProetaleImageIso j V).hom
    ((opensToProetale X).map (j.opensFunctor.map f))
    (openImmersionProetaleImageIso_naturality j f) y

/-- The small section equivalences commute with scheme-module restriction
maps. -/
theorem gmTorsorZariskiOpenSectionEquiv_naturality {V W : Y.Opens} (f : V ⟶ W)
    (x : ((gmTorsorZariskiModule X P).restrict j).val.obj (op W)) :
    gmTorsorZariskiOpenSectionEquiv j P V
        (((gmTorsorZariskiModule X P).restrict j).val.map f.op x) =
      (gmTorsorZariskiModule Y (proetaleTorsorRestriction j P)).val.map f.op
        (gmTorsorZariskiOpenSectionEquiv j P W x) := by
  apply (gmTorsorZariskiSectionEquiv Y (proetaleTorsorRestriction j P) V).injective
  let LX := proetaleTorsorAssociatedLine X P
  let LY := proetaleTorsorAssociatedLine Y (proetaleTorsorRestriction j P)
  let y : LX.val.obj (op (ProEt.mk (j ''ᵁ W).ι)) :=
    gmTorsorZariskiSectionEquiv X P (j ''ᵁ W) x
  let z : LX.val.obj (op ((proetaleCompose j).obj (ProEt.mk W.ι))) :=
    LX.val.map (openImmersionProetaleImageIso j W).hom.op y
  have hX := gmTorsorZariskiSectionEquiv_naturality X P (j.opensFunctor.map f) x
  have hI := gmTorsorZariskiOpen_image_map j P f y
  have hL := PresheafOfModules.naturality_apply
    (proetaleTorsorLineRestrictionIso j P).hom.val ((opensToProetale Y).map f).op z
  have hY := gmTorsorZariskiSectionEquiv_naturality Y
    (proetaleTorsorRestriction j P) f (gmTorsorZariskiOpenSectionEquiv j P W x)
  exact (gmTorsorZariskiOpenSectionEquiv_apply j P V _).trans
    ((congrArg (fun a : LX.val.obj (op (ProEt.mk (j ''ᵁ V).ι)) =>
      (proetaleTorsorLineRestrictionIso j P).hom.val.app (op (ProEt.mk V.ι))
        (LX.val.map (openImmersionProetaleImageIso j V).hom.op a)) hX).trans
      ((congrArg (fun a : LX.val.obj (op ((proetaleCompose j).obj (ProEt.mk V.ι))) =>
        (proetaleTorsorLineRestrictionIso j P).hom.val.app (op (ProEt.mk V.ι)) a) hI).trans
        (hL.trans
          ((congrArg (fun a : LY.val.obj (op (ProEt.mk W.ι)) =>
            LY.val.map ((opensToProetale Y).map f).op a)
            (gmTorsorZariskiOpenSectionEquiv_apply j P W x).symm).trans hY.symm))))

/-- Restricting the scheme module of a structural Gm torsor along any open
immersion gives the module of the restricted torsor. -/
def gmTorsorZariskiRestrictionIso :
    (gmTorsorZariskiModule X P).restrict j ≅
      gmTorsorZariskiModule Y (proetaleTorsorRestriction j P) :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk
      (fun V => (gmTorsorZariskiOpenSectionEquiv j P V.unop).toModuleIso)
      (by
        intro V W f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact gmTorsorZariskiOpenSectionEquiv_naturality j P f.unop x))

/-- In particular the global module restricts correctly to every open
subscheme, with no affine or supplied-comparison hypothesis. -/
def gmTorsorZariskiOpenIso (U : X.Opens) :
    (gmTorsorZariskiModule X P).restrict U.ι ≅
      gmTorsorZariskiModule U (proetaleOpenTorsor U P) :=
  gmTorsorZariskiRestrictionIso U.ι P

end Ladic
