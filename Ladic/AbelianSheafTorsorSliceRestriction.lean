/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.AbelianSheafTorsor
import Mathlib.CategoryTheory.Sites.Over

/-! The same torsor restricts to a slice site. Its local sections are
proved from its original covering sieve using the over-sieve
equivalence. -/
noncomputable section
namespace Ladic
open CategoryTheory Opposite
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {F : Sheaf J Ab.{w}}

/-- Restrict the original carrier and action along the slice forget functor. -/
def AbelianSheafTorsor.over (P : AbelianSheafTorsor F) (U : C) :
    AbelianSheafTorsor ((J.overPullback Ab.{w} U).obj F) where
  carrier := (J.overPullback (Type w) U).obj P.carrier
  act a p := P.act a p
  zero_act p := P.zero_act p
  add_act a b p := P.add_act a b p
  act_naturality f a p := P.act_naturality ((Over.forget U).op.map f) a p
  existsUnique_act p q := P.existsUnique_act p q
  locally_nonempty V := by
    rw [GrothendieckTopology.mem_over_iff]
    have he : (Sieve.overEquiv V)
        (sheafSectionsSieve ((J.overPullback (Type w) U).obj P.carrier) V) =
        sheafSectionsSieve P.carrier V.left := by
      ext W f
      rw [Sieve.overEquiv_iff]
      rfl
    rw [he]
    exact P.locally_nonempty V.left

theorem AbelianSheafTorsor.over_carrier (P : AbelianSheafTorsor F) (U : C) :
    (P.over U).carrier = (J.overPullback (Type w) U).obj P.carrier := rfl

end Ladic
