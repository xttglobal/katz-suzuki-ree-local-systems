/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.TorsorPairingTensorIso
public import Ladic.TorsorPairingTransport
public import Ladic.SheafH1TorsorAddition
public import Ladic.ProetaleH1LineClassification

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Addition in the Ext-defined H1(Gm) is the sheaf tensor product of
structural lines, not a transported definition of tensor. -/
def proetaleH1AssociatedLineAddIso (X : Scheme.{u})
    (x y : Sheaf.H.{u + 1, u + 1} (largeProetaleMultiplicativeGroup X) 1) :
    proetaleH1AssociatedLine X (x + y) ≅
      moduleTensor (R := (largeProetaleStructureRing X).obj)
        (proetaleH1AssociatedLine X x) (proetaleH1AssociatedLine X y) :=
  torsorPairingTensorIso (largeProetaleStructureRing X)
    ((proetaleH1TorsorAddPairing X (largeProetaleMultiplicativeGroup X) x y).restrictIso
      (largeProetaleStructureUnitsIso X))

end Ladic
