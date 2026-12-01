/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Ladic.GmTorsorZariskiModule
public import Ladic.GmTorsorZariskiOpenGeometry

/-! The section comparison for restricting the module of a structural
torsor along an open immersion. The scalar action is transported through
the image-open ring square. -/

@[expose] public noncomputable section
universe u u₁ u₂ v₁ v₂
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Restriction of a linear equivalence along a ring homomorphism, allowing
the two module carriers to inhabit different universes. -/
def moduleLinearEquivRestrictScalars
    {A : Type u₁} {B : Type u₂} [Ring A] [Ring B] (f : A →+* B)
    (M : ModuleCat.{v₁} B) (N : ModuleCat.{v₂} B) (e : M ≃ₗ[B] N) :
    (ModuleCat.restrictScalars f).obj M ≃ₗ[A]
      (ModuleCat.restrictScalars f).obj N where
  __ := e.toAddEquiv
  map_smul' r x := e.map_smul (f r) x

variable {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
  (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup X))

/-- On underlying groups, first restrict from the image-open object, then
use restriction of the associated equivariant function family. -/
def gmTorsorZariskiOpenLargeAddEquiv (V : Y.Opens) :
    (gmTorsorZariskiLargeModule X P).val.obj (op (j ''ᵁ V)) ≃+
      (gmTorsorZariskiLargeModule Y (proetaleTorsorRestriction j P)).val.obj (op V) :=
  (((proetaleTorsorAssociatedLine X P).val.presheaf.mapIso
    (openImmersionProetaleImageIso j V).op).addCommGroupIsoToAddEquiv).trans
      (((SheafOfModules.evaluation _ (op (ProEt.mk V.ι))).mapIso
        (proetaleTorsorLineRestrictionIso j P)).toLinearEquiv.toAddEquiv)

theorem gmTorsorZariskiOpenLargeAddEquiv_apply (V : Y.Opens)
    (x : (gmTorsorZariskiLargeModule X P).val.obj (op (j ''ᵁ V))) :
    gmTorsorZariskiOpenLargeAddEquiv j P V x =
      (proetaleTorsorLineRestrictionIso j P).hom.val.app (op (ProEt.mk V.ι))
        ((proetaleTorsorAssociatedLine X P).val.map
          (openImmersionProetaleImageIso j V).hom.op x) := rfl

/-- The coefficient action on a restriction is the inverse appIso action,
and the image-open square identifies it with the smaller scheme's
coefficients. -/
def gmTorsorZariskiOpenLargeSectionEquiv (V : Y.Opens) :
    (ModuleCat.restrictScalars (j.appIso V).inv.hom).obj
      ((gmTorsorZariskiLargeModule X P).val.obj (op (j ''ᵁ V))) ≃ₗ[Γ(Y, V)]
        (gmTorsorZariskiLargeModule Y (proetaleTorsorRestriction j P)).val.obj (op V) where
  __ := gmTorsorZariskiOpenLargeAddEquiv j P V
  map_smul' r x := by
    let L := proetaleTorsorAssociatedLine X P
    let K := proetaleTorsorAssociatedLine Y (proetaleTorsorRestriction j P)
    let k := (openImmersionProetaleImageIso j V).hom
    let a : (largeProetaleStructureRing X).obj.obj (op (ProEt.mk (j ''ᵁ V).ι)) :=
      ULift.up ((j ''ᵁ V).topIso.inv ((j.appIso V).inv r))
    let b : (largeProetaleStructureRing Y).obj.obj (op (ProEt.mk V.ι)) :=
      ULift.up (V.topIso.inv r)
    let y : L.val.obj (op (ProEt.mk (j ''ᵁ V).ι)) := x
    let z : L.val.obj (op ((proetaleCompose j).obj (ProEt.mk V.ι))) := L.val.map k.op y
    let t : K.val.obj (op (ProEt.mk V.ι)) :=
      (proetaleTorsorLineRestrictionIso j P).hom.val.app (op (ProEt.mk V.ι)) z
    have hc : (largeProetaleStructureRing X).obj.map k.op a = b :=
      congrArg ULift.up (openImmersion_isoImage_scalar j V r)
    have hs := L.val.map_smul k.op a y
    have hm := ((proetaleTorsorLineRestrictionIso j P).hom.val.app
      (op (ProEt.mk V.ι))).hom.map_smul b z
    change (proetaleTorsorLineRestrictionIso j P).hom.val.app (op (ProEt.mk V.ι))
      (L.val.map k.op (a • y)) = b • t
    exact (congrArg
      (fun w : L.val.obj (op ((proetaleCompose j).obj (ProEt.mk V.ι))) =>
        (proetaleTorsorLineRestrictionIso j P).hom.val.app (op (ProEt.mk V.ι)) w)
      (hs.trans (congrArg
        (fun c : (largeProetaleStructureRing X).obj.obj
          (op ((proetaleCompose j).obj (ProEt.mk V.ι))) => c • z) hc))).trans hm

/-- Small section comparison for an arbitrary open immersion. -/
def gmTorsorZariskiOpenSectionEquiv (V : Y.Opens) :
    ((gmTorsorZariskiModule X P).restrict j).val.obj (op V) ≃ₗ[Γ(Y, V)]
      (gmTorsorZariskiModule Y (proetaleTorsorRestriction j P)).val.obj (op V) :=
  (moduleLinearEquivRestrictScalars (j.appIso V).inv.hom _ _
    (gmTorsorZariskiSectionEquiv X P (j ''ᵁ V))).trans
      ((gmTorsorZariskiOpenLargeSectionEquiv j P V).trans
        (gmTorsorZariskiSectionEquiv Y (proetaleTorsorRestriction j P) V).symm)

/-- Evaluation of the comparison, stated without unfolding any chosen
inverse equivalence. -/
theorem gmTorsorZariskiOpenSectionEquiv_apply (V : Y.Opens)
    (x : ((gmTorsorZariskiModule X P).restrict j).val.obj (op V)) :
    gmTorsorZariskiSectionEquiv Y (proetaleTorsorRestriction j P) V
        (gmTorsorZariskiOpenSectionEquiv j P V x) =
      (proetaleTorsorLineRestrictionIso j P).hom.val.app (op (ProEt.mk V.ι))
        ((proetaleTorsorAssociatedLine X P).val.map
          (openImmersionProetaleImageIso j V).hom.op
          (gmTorsorZariskiSectionEquiv X P (j ''ᵁ V) x)) :=
  (gmTorsorZariskiSectionEquiv Y (proetaleTorsorRestriction j P) V).apply_symm_apply _

end Ladic
