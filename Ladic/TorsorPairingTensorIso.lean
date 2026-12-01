/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ModuleTensorFramePairing
public import Ladic.TorsorPairingComparison
public import Ladic.TorsorAssociatedLineMap
public import Ladic.ModuleFrameTorsorRecovery

@[expose] public noncomputable section

universe u v
namespace Ladic
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type (max u v)} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{max u v})
  {P Q T : AbelianSheafTorsor (ringUnitsSheaf R)}

/-- A pairing of structural-unit torsors identifies the associated line
of its target with the sheaf tensor of the two source lines. The tensor
is the sheafified tensor product, not defined via H1. -/
def torsorPairingTensorIso (b : AbelianSheafTorsor.Pairing P Q T) :
    torsorAssociatedLine R T ≅
      moduleTensor (R := R.obj) (torsorAssociatedLine R P) (torsorAssociatedLine R Q) :=
  (torsorAssociatedLineIsoOfHom R
    (b.compareHom (torsorAssociatedLineTensorPairing R P Q))).symm ≪≫
      moduleFrameTorsorAssociatedLineIso R _
        (moduleTensorLineTrivializations R _ _
          (torsorAssociatedLineTrivializationData R P)
          (torsorAssociatedLineTrivializationData R Q))

end Ladic
