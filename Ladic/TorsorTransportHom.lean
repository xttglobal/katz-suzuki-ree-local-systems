/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AbelianSheafTorsorTransport

@[expose] public noncomputable section
universe u v w
namespace Ladic
open CategoryTheory
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {F G : Sheaf J Ab.{w}}

/-- Transport an equivariant morphism through an isomorphism of acting sheaves. -/
def AbelianSheafTorsor.Hom.restrictIso
    {P Q : AbelianSheafTorsor G} (h : AbelianSheafTorsor.Hom P Q) (e : F ≅ G) :
    AbelianSheafTorsor.Hom (P.restrictIso e) (Q.restrictIso e) where
  hom := h.hom
  equivariant a p := h.equivariant (e.hom.hom.app _ a) p

/-- Transport through an isomorphism and its inverse recovers the
original action by an equivariant identity map. -/
def AbelianSheafTorsor.restrictIsoSymmHom (P : AbelianSheafTorsor F) (e : F ≅ G) :
    AbelianSheafTorsor.Hom P ((P.restrictIso e.symm).restrictIso e) where
  hom := 𝟙 P.carrier
  equivariant {U} a p := by
    change P.act a p = P.act (e.inv.hom.app U (e.hom.hom.app U a)) p
    exact congrArg (fun b => P.act b p)
      (congrArg (fun k : F ⟶ F => k.hom.app U a) e.hom_inv_id).symm

end Ladic
