/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.AbelianSheafTorsor

/-! Equivariance along a specified abelian coefficient morphism. The
original coefficient map is retained as data, including noninvertible
finite cyclic reductions. -/
noncomputable section
namespace Ladic
open CategoryTheory
universe u v w
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {F G H : Sheaf J Ab.{w}}

structure AbelianSheafTorsor.CoefficientHom (φ : F ⟶ G)
    (P : AbelianSheafTorsor F) (Q : AbelianSheafTorsor G) where
  hom : P.carrier ⟶ Q.carrier
  equivariant {U : Cᵒᵖ} (a : F.obj.obj U) (p : P.carrier.obj.obj U) :
    hom.hom.app U (P.act a p) = Q.act (φ.hom.app U a) (hom.hom.app U p)

def AbelianSheafTorsor.CoefficientHom.comp {φ : F ⟶ G} {ψ : G ⟶ H}
    {P : AbelianSheafTorsor F} {Q : AbelianSheafTorsor G} {T : AbelianSheafTorsor H}
    (f : AbelianSheafTorsor.CoefficientHom φ P Q)
    (g : AbelianSheafTorsor.CoefficientHom ψ Q T) :
    AbelianSheafTorsor.CoefficientHom (φ ≫ ψ) P T where
  hom := f.hom ≫ g.hom
  equivariant a p := (congrArg (g.hom.hom.app _) (f.equivariant a p)).trans
    (g.equivariant (φ.hom.app _ a) (f.hom.hom.app _ p))

end Ladic
