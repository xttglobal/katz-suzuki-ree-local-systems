/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AbelianSheafTorsorPairing
public import Ladic.AbelianSheafTorsorTransport

@[expose] public noncomputable section
universe u v w
namespace Ladic.AbelianSheafTorsor.Pairing
open CategoryTheory
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {F G : Sheaf J Ab.{w}} {P Q T : AbelianSheafTorsor G}

/-- Transport a torsor pairing through a coefficient isomorphism. -/
def restrictIso (b : Pairing P Q T) (e : F ≅ G) :
    Pairing (P.restrictIso e) (Q.restrictIso e) (T.restrictIso e) where
  app := b.app
  naturality := b.naturality
  equivariant {U} a c p q :=
    (b.equivariant (e.hom.hom.app U a) (e.hom.hom.app U c) p q).trans
      (congrArg (fun d => T.act d (b.app p q)) ((e.hom.hom.app U).hom.map_add a c).symm)

end Ladic.AbelianSheafTorsor.Pairing
