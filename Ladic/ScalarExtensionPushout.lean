/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CommAlgRestrictComparison
public import Ladic.TensorModelPushout

@[expose] public section
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- The left tensor-factor map into scalar extension, with the
restricted R-algebra structure. -/
noncomputable def commAlgScalarLeft (R B : Type u)
    [CommRing R] [CommRing B] [Algebra R B] (A : CommAlgCat.{u} R) :
    CommAlgCat.of R B ⟶ (commAlgBaseChange R B ⋙ commAlgRestrict R B).obj A :=
  CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft : B →ₐ[R] B ⊗[R] A) ≫
    (commAlgRestrictIso R B (B ⊗[R] A)).inv

/-- The scalar-extension unit is the pushout of R → B. -/
theorem commAlgScalarUnit_isPushout (R B : Type u)
    [CommRing R] [CommRing B] [Algebra R B] (A : CommAlgCat.{u} R) :
    IsPushout (commAlgUnit R A) (commAlgUnit R (CommAlgCat.of R B))
      ((commAlgBaseChangeAdjunction R B).unit.app A) (commAlgScalarLeft R B A) := by
  let e := (commAlgRestrictIso R B (B ⊗[R] A)).symm
  refine (commAlg_tensor_isPushout R R B A).flip.of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) e ?_ ?_ ?_ ?_
  · ext
  · ext
  · ext x
    rfl
  · ext x
    rfl

/-- Iterated scalar extension is the self-pushout of its unit. The two
arrows are the unit at the extension and extension of the unit. -/
theorem commAlgScalarUnit_self_isPushout (R B : Type u)
    [CommRing R] [CommRing B] [Algebra R B] (A : CommAlgCat.{u} R) :
    IsPushout ((commAlgBaseChangeAdjunction R B).unit.app A)
      ((commAlgBaseChangeAdjunction R B).unit.app A)
      ((commAlgBaseChangeAdjunction R B).unit.app
        ((commAlgBaseChange R B ⋙ commAlgRestrict R B).obj A))
      ((commAlgBaseChange R B ⋙ commAlgRestrict R B).map
        ((commAlgBaseChangeAdjunction R B).unit.app A)) := by
  let K := commAlgBaseChange R B ⋙ commAlgRestrict R B
  let η := (commAlgBaseChangeAdjunction R B).unit
  have ht := commAlgUnit_comp R (η.app A)
  have hl : commAlgScalarLeft R B A ≫ K.map (η.app A) =
      commAlgScalarLeft R B (K.obj A) := by ext x; rfl
  have hp := commAlgScalarUnit_isPushout R B (K.obj A)
  rw [← ht, ← hl] at hp
  exact hp.of_left (η.naturality (η.app A)) (commAlgScalarUnit_isPushout R B A)

end Ladic
