/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleLargeStructureRing
public import Ladic.AbelianSheafTorsorTransport
public import Ladic.TorsorAssociatedLineFrames

@[expose] public noncomputable section

universe u
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (X : Scheme.{u}) (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup X))

/-- The same geometric torsor viewed under the units of the lifted
structure ring, via the proved unit-sheaf comparison. -/
def proetaleStructureUnitsTorsor :
    AbelianSheafTorsor (ringUnitsSheaf (largeProetaleStructureRing X)) :=
  P.restrictIso (largeProetaleStructureUnitsIso X)

/-- The structural module line associated to a large geometric Gm-torsor
on the scheme's pro-etale site. -/
def proetaleTorsorAssociatedLine :
    SheafOfModules.{u + 1} (frameCoefficientRing (largeProetaleStructureRing X)) :=
  torsorAssociatedLine.{u + 1, u} (largeProetaleStructureRing X) (proetaleStructureUnitsTorsor X P)

/-- Local torsor sections give slice-module trivializations; the
covering assertion follows from the torsor's local nonemptiness. -/
def proetaleTorsorAssociatedLineTrivializations :
    ModuleLineTrivializationData (largeProetaleStructureRing X) (proetaleTorsorAssociatedLine X P) :=
  torsorAssociatedLineTrivializationData.{u + 1, u}
    (largeProetaleStructureRing X) (proetaleStructureUnitsTorsor X P)

/-- Frames of the associated structural module, acted on by the original
large geometric Gm through the proved inverse unit comparison. -/
def proetaleTorsorAssociatedFrameTorsor :
    AbelianSheafTorsor (largeProetaleMultiplicativeGroup X) :=
  (moduleFrameTorsor (largeProetaleStructureRing X) (proetaleTorsorAssociatedLine X P)
    (proetaleTorsorAssociatedLineTrivializations X P)).restrictIso
      (largeProetaleStructureUnitsIso X).symm

/-- Recovery of the original geometric torsor's underlying sheaf as the
frame sheaf of its associated locally free rank-one module. -/
def proetaleTorsorAssociatedLineFrameIso :
    P.carrier ≅ (moduleLineFrameSheaf (largeProetaleStructureRing X)
      (proetaleTorsorAssociatedLine X P)) :=
  torsorAssociatedLineFrameIso.{u + 1, u}
    (largeProetaleStructureRing X) (proetaleStructureUnitsTorsor X P)

/-- The recovery is equivariant for the original large structural Gm,
not merely a bijection of the underlying sheaves. -/
def proetaleTorsorAssociatedLineFrameHom :
    AbelianSheafTorsor.Hom P (proetaleTorsorAssociatedFrameTorsor X P) where
  hom := (proetaleTorsorAssociatedLineFrameIso X P).hom
  equivariant {U} a p := by
    let e := largeProetaleStructureUnitsIso X
    let b : (ringUnitsSheaf (largeProetaleStructureRing X)).obj.obj U := e.inv.hom.app U a
    have hab : e.hom.hom.app U b = a :=
      congrArg (fun k => k.hom.app U a) e.inv_hom_id
    have h := (torsorAssociatedLineFrameHom.{u + 1, u}
      (largeProetaleStructureRing X) (proetaleStructureUnitsTorsor X P)).equivariant b p
    exact (congrArg (fun c => (proetaleTorsorAssociatedLineFrameIso X P).hom.hom.app U
      (P.act c p)) hab.symm).trans h

end Ladic
