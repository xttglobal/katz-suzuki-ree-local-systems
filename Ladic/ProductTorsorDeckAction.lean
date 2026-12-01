/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleCover

/-! The product action and its two equivariant torsor projections. The
deck-map isomorphism for the product is a separate geometric proof. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme.{u}} {U V : X.ProEt} {G H : Type u} [Group G] [Group H]
  (a : G →* Aut U) (b : H →* Aut V)

def productTorsorDeckAction : G × H →* Aut (U ⨯ V) where
  toFun g := prod.mapIso (a g.1) (b g.2)
  map_one' := by
    apply Iso.ext
    change prod.map ((a 1).hom) ((b 1).hom) = 𝟙 (U ⨯ V)
    rw [map_one, map_one]
    change prod.map (𝟙 U) (𝟙 V) = 𝟙 (U ⨯ V)
    apply prod.hom_ext <;> simp
  map_mul' g h := by
    apply Iso.ext
    change prod.map ((a (g.1 * h.1)).hom) ((b (g.2 * h.2)).hom) =
      prod.map (a h.1).hom (b h.2).hom ≫ prod.map (a g.1).hom (b g.2).hom
    rw [map_mul, map_mul]
    change prod.map ((a h.1).hom ≫ (a g.1).hom) ((b h.2).hom ≫ (b g.2).hom) = _
    apply prod.hom_ext <;> simp only [Category.assoc, prod.map_fst, prod.map_snd, prod.map_fst_assoc, prod.map_snd_assoc]

theorem productTorsorDeckAction_fst (g : G × H) :
    (productTorsorDeckAction a b g).inv ≫ prod.fst = prod.fst ≫ (a g.1).inv :=
  prod.map_fst _ _

theorem productTorsorDeckAction_snd (g : G × H) :
    (productTorsorDeckAction a b g).inv ≫ prod.snd = prod.snd ≫ (b g.2).inv :=
  prod.map_snd _ _

end Ladic
