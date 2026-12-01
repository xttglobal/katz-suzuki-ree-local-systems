/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IndEtaleCechDiagram
public import Ladic.IndEtaleHenselization
public import Ladic.CechUnitBaseChange

/-! The two projections in the affine Čech diagram commute with base
change through the canonical tensor-product double-overlap map. -/

@[expose] public noncomputable section
universe u
namespace Ladic.IndEtaleCech
open CategoryTheory TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (R S A : Type u) [CommRing R] [CommRing S] [CommRing A]
  [Algebra R S] [Algebra R A] (hS : IsIndEtale R S)

def baseChangeDouble :
    (indEtaleBaseChangeFunctor R A).obj (double R S hS) ⟶
      double A (A ⊗[R] S) (indEtale_baseChange R S A hS) :=
  ObjectProperty.homMk (CommAlgCat.ofHom (cechUnitBaseChangeDoubleEquiv R S A).toAlgHom)

theorem baseChange_left :
    (indEtaleBaseChangeFunctor R A).map (left R S hS) ≫ baseChangeDouble R S A hS =
      left A (A ⊗[R] S) (indEtale_baseChange R S A hS) := by
  letI : Algebra R (double A (A ⊗[R] S) (indEtale_baseChange R S A hS)).obj :=
    Algebra.compHom _ (algebraMap R A)
  letI : IsScalarTower R A (double A (A ⊗[R] S) (indEtale_baseChange R S A hS)).obj :=
    .of_algebraMap_eq' rfl
  apply ObjectProperty.hom_ext
  apply CommAlgCat.hom_ext
  apply Algebra.TensorProduct.ext
  · exact Subsingleton.elim _ _
  · apply AlgHom.ext
    intro s
    change cechUnitBaseChangeDoubleEquiv R S A
      ((1 : A) ⊗ₜ[R] (s ⊗ₜ[R] (1 : S))) =
        ((1 : A) ⊗ₜ[R] s) ⊗ₜ[A] (1 : A ⊗[R] S)
    simp only [cechUnitBaseChangeDoubleEquiv_tmul, Algebra.TensorProduct.one_def]

theorem baseChange_right :
    (indEtaleBaseChangeFunctor R A).map (right R S hS) ≫ baseChangeDouble R S A hS =
      right A (A ⊗[R] S) (indEtale_baseChange R S A hS) := by
  letI : Algebra R (double A (A ⊗[R] S) (indEtale_baseChange R S A hS)).obj :=
    Algebra.compHom _ (algebraMap R A)
  letI : IsScalarTower R A (double A (A ⊗[R] S) (indEtale_baseChange R S A hS)).obj :=
    .of_algebraMap_eq' rfl
  apply ObjectProperty.hom_ext
  apply CommAlgCat.hom_ext
  apply Algebra.TensorProduct.ext
  · exact Subsingleton.elim _ _
  · apply AlgHom.ext
    intro s
    change cechUnitBaseChangeDoubleEquiv R S A
      ((1 : A) ⊗ₜ[R] ((1 : S) ⊗ₜ[R] s)) =
        (1 : A ⊗[R] S) ⊗ₜ[A] ((1 : A) ⊗ₜ[R] s)
    simp only [cechUnitBaseChangeDoubleEquiv_tmul, Algebra.TensorProduct.one_def]

end Ladic.IndEtaleCech
