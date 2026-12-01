/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ShortExactSheafFiberPairingFamily

@[expose] public noncomputable section

universe u v
namespace Ladic
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

attribute [local irreducible] shortExactSheafFiberTorsor

section Cohomology
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [EnoughInjectives (Sheaf J Ab.{max u v})]
  [HasExt.{max u v} (Sheaf J Ab.{max u v})]
  (F : Sheaf J Ab.{max u v}) (x y : Sheaf.H.{max u v, max u v} F 1)

/-- Addition in existing Ext-defined H1 is realized by a natural,
bilinearly equivariant pairing of its fiber torsors. The generic
boundary comparison handles the nonadditive chosen lifts. -/
def sheafH1TorsorAddPairing :=
  shortExactSheafFiberPairingFamily (injectiveCokernelSequence F)
    (injectiveCokernelSequence_shortExact F)
    (Sheaf.H.{max u v, max u v} F 1) (AddMonoidHom.id _)
    (sheafH1CokernelSection F) (sheafH1CokernelSection_naturality F)
    (sheafH1PresentationMap F) (fun _ _ => rfl)
    (sheafH1PresentationMap_boundary F) x y

end Cohomology

/-- The pro-etale H1 addition pairing, with no extra Ext or injective
hypotheses on the scheme. -/
def proetaleH1TorsorAddPairing (X : Scheme.{u})
    (F : Sheaf (ProEt.topology X) Ab.{u + 1})
    (x y : Sheaf.H.{u + 1, u + 1} F 1) : AbelianSheafTorsor.Pairing
      (proetaleH1FiberTorsor X F x) (proetaleH1FiberTorsor X F y)
      (proetaleH1FiberTorsor X F (x + y)) :=
  sheafH1TorsorAddPairing F x y

end Ladic
