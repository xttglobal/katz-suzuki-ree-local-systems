/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ModuleTensorLineFrames
public import Ladic.AbelianSheafTorsorPairing
public import Ladic.TorsorAssociatedLineFrames
public import Ladic.SheafH1TorsorClass

@[expose] public noncomputable section

universe u v
namespace Ladic
open CategoryTheory Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type (max u v)} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{max u v})
  (M N : SheafOfModules.{max u v} (frameCoefficientRing R))
  (qM : ModuleLineTrivializationData R M) (qN : ModuleLineTrivializationData R N)

/-- The sheaf tensor of locally trivial module lines has local rank-one
trivializations on the common cover by pairs of frames. -/
def moduleTensorLineTrivializations :
    ModuleLineTrivializationData R (moduleTensor (R := R.obj) M N) where
  I := Σ U : C, (moduleLineFrameSheaf R M).obj.obj (op U) ×
    (moduleLineFrameSheaf R N).obj.obj (op U)
  X i := i.1
  coversTop U := by
    apply J.superset_covering _ (J.intersection_covering
      (moduleLineFrameSheaf_locally_nonempty R M qM U)
      (moduleLineFrameSheaf_locally_nonempty R N qN U))
    intro V f hf
    obtain ⟨p⟩ := hf.1
    obtain ⟨q⟩ := hf.2
    exact ⟨⟨V, p, q⟩, ⟨𝟙 V⟩⟩
  trivialization i := moduleFrameTrivialization R (moduleTensor (R := R.obj) M N) i.1
    (moduleTensorLineFrame R M N i.1 i.2.1 i.2.2)

/-- The tensor of two frames defines the natural pairing of frame
torsors, with multiplication of their structural units. -/
def moduleTensorFramePairing : AbelianSheafTorsor.Pairing
    (moduleFrameTorsor R M qM) (moduleFrameTorsor R N qN)
    (moduleFrameTorsor R (moduleTensor (R := R.obj) M N)
      (moduleTensorLineTrivializations R M N qM qN)) where
  app {U} p q := moduleTensorLineFrame R M N U.unop p q
  naturality {U V} f p q := moduleTensorLineFrame_restrict R M N f.unop p q
  equivariant {U} a b p q := moduleTensorLineFrame_unitAction R M N U.unop
    ((a : Additive ((R.obj.obj U)ˣ)).toMul) ((b : Additive ((R.obj.obj U)ˣ)).toMul) p q

variable (P Q : AbelianSheafTorsor (ringUnitsSheaf R))

/-- Pairing the canonical frames gives the structural-unit torsor pairing
for the tensor of the two associated lines. -/
def torsorAssociatedLineTensorPairing :=
  (moduleTensorFramePairing R (torsorAssociatedLine R P) (torsorAssociatedLine R Q)
    (torsorAssociatedLineTrivializationData R P) (torsorAssociatedLineTrivializationData R Q)).precomp (ringUnitsSheaf R)
      (torsorAssociatedLineFrameHom R P) (torsorAssociatedLineFrameHom R Q)

end Ladic
