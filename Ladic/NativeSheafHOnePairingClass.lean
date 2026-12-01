/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeSheafHOneTorsorClass
import Ladic.TorsorPairingComparison
import Ladic.ModuleTensorFramePairing
import Ladic.SheafH1TorsorAddition

/-! A pairing of original torsors computes addition in the original Ext
H1. The canonical fiber-class maps and pairing comparison prove the
identity; it is not a supplied cohomology formula. Used for the original
direct-image tensor frames. -/
noncomputable section
namespace Ladic
open CategoryTheory
universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Type (max u v)} [Category.{v} C] {J : GrothendieckTopology C}
  [EnoughInjectives (Sheaf J Ab.{max u v})]
  [HasExt.{max u v} (Sheaf J Ab.{max u v})]
  (F : Sheaf J Ab.{max u v})

theorem nativeSheafHOneTorsorClass_pairing
    (P Q T : AbelianSheafTorsor F) (b : AbelianSheafTorsor.Pairing P Q T) :
    nativeSheafHOneTorsorClass F T =
      nativeSheafHOneTorsorClass F P + nativeSheafHOneTorsorClass F Q := by
  let x := nativeSheafHOneTorsorClass F P
  let y := nativeSheafHOneTorsorClass F Q
  let b' := b.precomp F (nativeSheafHOneTorsorClassHom F P).inv
    (nativeSheafHOneTorsorClassHom F Q).inv
  exact nativeSheafHOneTorsorClass_eq_of_hom F T (x + y)
    (b'.compareHom (sheafH1TorsorAddPairing F x y))

end Ladic
