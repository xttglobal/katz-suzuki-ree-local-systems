/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.CategoryTheory.Adjunction.Limits

@[expose] public section
open CategoryTheory CategoryTheory.Limits TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

/-- Restriction of scalars for commutative algebras. -/
def commAlgRestrict : CommAlgCat.{u} S ⥤ CommAlgCat.{u} R where
  obj B :=
    letI : Algebra R B := Algebra.compHom B (algebraMap R S)
    CommAlgCat.of R B
  map {A B} f :=
    letI : Algebra R A := Algebra.compHom A (algebraMap R S)
    letI : Algebra R B := Algebra.compHom B (algebraMap R S)
    haveI : IsScalarTower R S A := .of_algebraMap_eq' rfl
    haveI : IsScalarTower R S B := .of_algebraMap_eq' rfl
    CommAlgCat.ofHom (f.hom.restrictScalars R)

/-- Scalar extension is the tensor product with the new base ring. -/
def commAlgBaseChange : CommAlgCat.{u} R ⥤ CommAlgCat.{u} S where
  obj A := CommAlgCat.of S (S ⊗[R] A)
  map f := CommAlgCat.ofHom (Algebra.TensorProduct.map (AlgHom.id S S) f.hom)
  map_id _ := CommAlgCat.hom_ext Algebra.TensorProduct.map_id
  map_comp f g := by
    apply CommAlgCat.hom_ext
    exact Algebra.TensorProduct.map_id_comp g.hom f.hom

/-- The tensor-product universal property as an equivalence of categorical hom sets. -/
def commAlgBaseChangeHomEquiv (A : CommAlgCat.{u} R) (B : CommAlgCat.{u} S) :
    ((commAlgBaseChange R S).obj A ⟶ B) ≃ (A ⟶ (commAlgRestrict R S).obj B) :=
  letI : Algebra R B := Algebra.compHom B (algebraMap R S)
  haveI : IsScalarTower R S B := .of_algebraMap_eq' rfl
  { toFun := fun f => CommAlgCat.ofHom
      ((Algebra.TensorProduct.liftEquivRight R S A B).symm f.hom)
    invFun := fun f => CommAlgCat.ofHom
      (Algebra.TensorProduct.liftEquivRight R S A B f.hom)
    left_inv := fun f => CommAlgCat.hom_ext
      ((Algebra.TensorProduct.liftEquivRight R S A B).apply_symm_apply f.hom)
    right_inv := fun f => CommAlgCat.hom_ext
      ((Algebra.TensorProduct.liftEquivRight R S A B).symm_apply_apply f.hom) }

def commAlgBaseChangeAdjunction : commAlgBaseChange R S ⊣ commAlgRestrict R S :=
  Adjunction.mkOfHomEquiv
    { homEquiv := commAlgBaseChangeHomEquiv R S
      homEquiv_naturality_left_symm := by
        intro A A' B f g
        letI : Algebra R B := Algebra.compHom B (algebraMap R S)
        haveI : IsScalarTower R S B := .of_algebraMap_eq' rfl
        apply CommAlgCat.hom_ext
        change (Algebra.TensorProduct.lift (Algebra.ofId S B) (g.hom.comp f.hom)
          (fun _ _ => Commute.all _ _)) =
          (Algebra.TensorProduct.lift (Algebra.ofId S B) g.hom
            (fun _ _ => Commute.all _ _)).comp
            (Algebra.TensorProduct.map (AlgHom.id S S) f.hom)
        ext <;> simp <;> rfl
      homEquiv_naturality_right := by
        intro A B B' f g
        ext x
        rfl }

instance commAlgBaseChange_preservesColimits : PreservesColimits (commAlgBaseChange R S) :=
  (commAlgBaseChangeAdjunction R S).leftAdjoint_preservesColimits

end Ladic
