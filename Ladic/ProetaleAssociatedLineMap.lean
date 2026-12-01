/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.TorsorAssociatedLineMap
public import Ladic.TorsorTransportHom
public import Ladic.ProetaleTorsorAssociatedLine

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry

/-- Equivariant maps of the geometric Gm torsors induce isomorphisms of
their structural module lines. -/
def proetaleAssociatedLineIsoOfHom (X : Scheme.{u})
    {P Q : AbelianSheafTorsor (largeProetaleMultiplicativeGroup X)}
    (h : AbelianSheafTorsor.Hom P Q) :
    proetaleTorsorAssociatedLine X Q ≅ proetaleTorsorAssociatedLine X P :=
  torsorAssociatedLineIsoOfHom (largeProetaleStructureRing X)
    (h.restrictIso (largeProetaleStructureUnitsIso X))

end Ladic
