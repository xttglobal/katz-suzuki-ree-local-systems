/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ModuleLineFrameIsoMap

/-! Frame sheaves and local rank-one trivializations are preserved by an
isomorphism of structural module sheaves. -/

@[expose] public noncomputable section
universe u v w
namespace Ladic
open CategoryTheory Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type w} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{u})
  {M N : SheafOfModules.{u} (frameCoefficientRing R)} (e : M ≅ N)

/-- Transport of frames is a sheaf isomorphism, with the inverse induced
by the inverse module-sheaf isomorphism. -/
def moduleLineFrameTransportIso : moduleLineFrameSheaf R M ≅ moduleLineFrameSheaf R N where
  hom := moduleLineFrameIsoMap R e
  inv := moduleLineFrameIsoMap R e.symm
  hom_inv_id := by
    ext U x
    apply Subtype.ext
    exact congrArg (fun k : M ⟶ M => k.val.app U x.val) e.hom_inv_id
  inv_hom_id := by
    ext U x
    apply Subtype.ext
    exact congrArg (fun k : N ⟶ N => k.val.app U x.val) e.inv_hom_id

/-- Transport retains the covering family and sends its local bases
through the given module isomorphism. -/
def moduleLineTrivializationData_transport (q : ModuleLineTrivializationData R M) :
    ModuleLineTrivializationData R N where
  I := q.I
  X := q.X
  coversTop := q.coversTop
  trivialization i := moduleFrameTrivialization R N (q.X i)
    ((moduleLineFrameIsoMap R e).hom.app (op (q.X i))
      (moduleFrameOfTrivialization R M (q.X i) (q.trivialization i)))

/-- The transported frame torsor is linked by the equivariant map, with
no independently chosen action or comparison. -/
def moduleLineFrameTransportHom (q : ModuleLineTrivializationData R M) :
    AbelianSheafTorsor.Hom (moduleFrameTorsor R M q)
      (moduleFrameTorsor R N (moduleLineTrivializationData_transport R e q)) :=
  moduleLineFrameIsoTorsorHom R e q (moduleLineTrivializationData_transport R e q)

end Ladic
