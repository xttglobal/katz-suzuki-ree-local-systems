/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
import Ladic.IndEtaleComposition
public import Ladic.IndEtaleAlgebraBasic
public import Ladic.CechUnitCoaction

/-! The algebra maps in the double and triple affine Čech overlaps. -/

@[expose] public noncomputable section
open CategoryTheory TensorProduct
universe u
namespace Ladic.IndEtaleCech
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
  (hS : IsIndEtale R S)

def single : IndEtaleAlgebra R := ⟨CommAlgCat.of R S, hS⟩

def double : IndEtaleAlgebra R :=
  ⟨CommAlgCat.of R (S ⊗[R] S), by
    exact indEtale_comp R S (S ⊗[R] S) hS (indEtale_baseChange R S S hS)⟩

def triple : IndEtaleAlgebra R :=
  ⟨CommAlgCat.of R (S ⊗[R] (S ⊗[R] S)), by
    exact indEtale_comp R S (S ⊗[R] (S ⊗[R] S)) hS
      (indEtale_baseChange R (S ⊗[R] S) S (double R S hS).property)⟩

def left : single R S hS ⟶ double R S hS :=
  ObjectProperty.homMk (CommAlgCat.ofHom Algebra.TensorProduct.includeLeft)

def right : single R S hS ⟶ double R S hS :=
  ObjectProperty.homMk (CommAlgCat.ofHom Algebra.TensorProduct.includeRight)

def diagonal : double R S hS ⟶ single R S hS :=
  ObjectProperty.homMk (CommAlgCat.ofHom (Algebra.TensorProduct.lmul' R))

def edge12 : double R S hS ⟶ triple R S hS :=
  ObjectProperty.homMk (CommAlgCat.ofHom ((Ladic.cechUnit12 R S).restrictScalars R))

def edge13 : double R S hS ⟶ triple R S hS :=
  ObjectProperty.homMk (CommAlgCat.ofHom ((Ladic.cechUnit13 R S).restrictScalars R))

def edge23 : double R S hS ⟶ triple R S hS :=
  ObjectProperty.homMk (CommAlgCat.ofHom (Ladic.cechUnit23 R S))

def vertex1 : single R S hS ⟶ triple R S hS :=
  ObjectProperty.homMk (CommAlgCat.ofHom Algebra.TensorProduct.includeLeft)

def vertex2 : single R S hS ⟶ triple R S hS :=
  ObjectProperty.homMk (CommAlgCat.ofHom
    (Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeLeft))

def vertex3 : single R S hS ⟶ triple R S hS :=
  ObjectProperty.homMk (CommAlgCat.ofHom
    (Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeRight))

@[simp] theorem left_diagonal : left R S hS ≫ diagonal R S hS = 𝟙 _ := by
  ext x
  change Algebra.TensorProduct.lmul' R ((x : S) ⊗ₜ[R] (1 : S)) = x
  simp
  exact mul_one (x : S)

@[simp] theorem right_diagonal : right R S hS ≫ diagonal R S hS = 𝟙 _ := by
  ext x
  change Algebra.TensorProduct.lmul' R ((1 : S) ⊗ₜ[R] (x : S)) = x
  simp

@[simp] theorem left_edge12 : left R S hS ≫ edge12 R S hS = vertex1 R S hS := by
  ext x
  change Ladic.cechUnit12 R S ((x : S) ⊗ₜ[R] (1 : S)) =
    (x : S) ⊗ₜ[R] (1 : S ⊗[R] S)
  simp [Ladic.cechUnit12, Algebra.TensorProduct.one_def] <;> rfl

@[simp] theorem right_edge12 : right R S hS ≫ edge12 R S hS = vertex2 R S hS := by
  ext x
  change Ladic.cechUnit12 R S ((1 : S) ⊗ₜ[R] (x : S)) =
    (1 : S) ⊗ₜ[R] ((x : S) ⊗ₜ[R] (1 : S))
  simp [Ladic.cechUnit12, Algebra.TensorProduct.one_def] <;> rfl

@[simp] theorem left_edge13 : left R S hS ≫ edge13 R S hS = vertex1 R S hS := by
  ext x
  change Ladic.cechUnit13 R S ((x : S) ⊗ₜ[R] (1 : S)) =
    (x : S) ⊗ₜ[R] (1 : S ⊗[R] S)
  simp [Ladic.cechUnit13, Algebra.TensorProduct.one_def] <;> rfl

@[simp] theorem right_edge13 : right R S hS ≫ edge13 R S hS = vertex3 R S hS := by
  ext x
  change Ladic.cechUnit13 R S ((1 : S) ⊗ₜ[R] (x : S)) =
    (1 : S) ⊗ₜ[R] ((1 : S) ⊗ₜ[R] (x : S))
  simp [Ladic.cechUnit13, Algebra.TensorProduct.one_def] <;> rfl

@[simp] theorem left_edge23 : left R S hS ≫ edge23 R S hS = vertex2 R S hS := by
  ext x
  rfl

@[simp] theorem right_edge23 : right R S hS ≫ edge23 R S hS = vertex3 R S hS := by
  ext x
  rfl

end Ladic.IndEtaleCech
