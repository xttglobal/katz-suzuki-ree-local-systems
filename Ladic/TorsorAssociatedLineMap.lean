/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.TorsorAssociatedLine
public import Ladic.SheafH1TorsorUniqueClass

@[expose] public noncomputable section

universe u v
namespace Ladic
open CategoryTheory Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type (max u v)} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{max u v})
  {P Q : AbelianSheafTorsor (ringUnitsSheaf R)}

/-- Equivariant pullback preserves natural functions of weight minus one. -/
def torsorAssociatedLineSectionsMap (h : AbelianSheafTorsor.Hom P Q) (U : Cᵒᵖ) :
    torsorAssociatedLineSections R Q U →ₗ[R.obj.obj U]
      torsorAssociatedLineSections R P U where
  toFun x := ⟨fun V p => x.1 V (h.hom.hom.app (op V.left) p), by
    constructor
    · intro V W f p
      exact (x.2.1 V W f (h.hom.hom.app (op V.left) p)).trans
        (congrArg (x.1 W)
          (congrArg (fun k => k p) (h.hom.hom.naturality f.left.op)).symm)
    · intro V a p
      exact (congrArg (x.1 V) (h.equivariant (Additive.ofMul a) p)).trans
        (x.2.2 V a (h.hom.hom.app (op V.left) p))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- An equivariant morphism induces a structural module-sheaf map. -/
def torsorAssociatedLineMap (h : AbelianSheafTorsor.Hom P Q) :
    torsorAssociatedLine R Q ⟶ torsorAssociatedLine R P where
  val :=
    { app := fun U => by
        change ModuleCat.of (R.obj.obj U) (torsorAssociatedLineSections R Q U) ⟶
          ModuleCat.of (R.obj.obj U) (torsorAssociatedLineSections R P U)
        exact ModuleCat.ofHom (torsorAssociatedLineSectionsMap R h U)
      naturality := by
        intro U V f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        rfl }

/-- Equivariant torsor maps are isomorphisms, and pullback therefore gives
an isomorphism of the associated structural module lines. -/
def torsorAssociatedLineIsoOfHom (h : AbelianSheafTorsor.Hom P Q) :
    torsorAssociatedLine R Q ≅ torsorAssociatedLine R P where
  hom := torsorAssociatedLineMap R h
  inv := torsorAssociatedLineMap R h.inv
  hom_inv_id := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext V p
    letI := h.isIso
    exact congrArg (x.1 V)
      (congrArg (fun g : Q.carrier ⟶ Q.carrier => g.hom.app (op V.left) p)
        (IsIso.inv_hom_id h.hom))
  inv_hom_id := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext V p
    letI := h.isIso
    exact congrArg (x.1 V)
      (congrArg (fun g : P.carrier ⟶ P.carrier => g.hom.app (op V.left) p)
        (IsIso.hom_inv_id h.hom))

end Ladic
