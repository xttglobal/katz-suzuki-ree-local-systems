/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.GmTorsorZariskiOpenGeometry

/-! The inverse image-chart ring map transports top sections to the
original open-immersion structure-ring isomorphism. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem nativeOpenImageRingTransport {X Y : Scheme.{u}}
    (j : Y ⟶ X) [IsOpenImmersion j] (V : Y.Opens) (r : Γ(Y, V)) :
    (j ''ᵁ V).topIso.hom
        ((j.isoImage V).inv.appTop (V.topIso.inv r)) =
      (j.appIso V).inv r := by
  have h := openImmersion_isoImage_scalar j V r
  have hc := congrArg (fun z => (j.isoImage V).inv.appTop z) h
  have he : (j.isoImage V).inv.appTop
      ((j.isoImage V).hom.appTop
        ((j ''ᵁ V).topIso.inv ((j.appIso V).inv r))) =
      (j ''ᵁ V).topIso.inv ((j.appIso V).inv r) :=
    ConcreteCategory.congr_hom
      ((Scheme.Γ.mapIso (j.isoImage V).op).hom_inv_id) _
  have hi := hc.symm.trans he
  exact (congrArg (fun z => (j ''ᵁ V).topIso.hom z) hi).trans
    (ConcreteCategory.congr_hom (j ''ᵁ V).topIso.inv_hom_id _)

end Ladic
