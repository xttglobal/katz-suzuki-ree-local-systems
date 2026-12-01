/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CechUnitCoaction

/-! Base change of the affine double and triple overlaps, and of
normalized unit cocycles. -/

@[expose] public noncomputable section
open TensorProduct
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (R S A : Type*) [CommRing R] [CommRing S] [CommRing A]
  [Algebra R S] [Algebra R A]

/-- The double overlap of the base-changed cover is base change of the
original double overlap, with its tensor coordinates retained. -/
def cechUnitBaseChangeDoubleEquiv :
    A ⊗[R] (S ⊗[R] S) ≃ₐ[A] (A ⊗[R] S) ⊗[A] (A ⊗[R] S) :=
  (Algebra.TensorProduct.assoc R R A A S S).symm.trans
    (Algebra.TensorProduct.cancelBaseChange R A A (A ⊗[R] S) S).symm

@[simp] theorem cechUnitBaseChangeDoubleEquiv_tmul (a : A) (s t : S) :
    cechUnitBaseChangeDoubleEquiv R S A (a ⊗ₜ[R] (s ⊗ₜ[R] t)) =
      (a ⊗ₜ[R] s) ⊗ₜ[A] ((1 : A) ⊗ₜ[R] t) := by
  simp [cechUnitBaseChangeDoubleEquiv]

/-- The pullback map on functions on the double overlap. -/
def cechUnitBaseChangeMap :
    S ⊗[R] S →ₐ[R] (A ⊗[R] S) ⊗[A] (A ⊗[R] S) :=
  ((cechUnitBaseChangeDoubleEquiv R S A).toAlgHom.restrictScalars R).comp
    Algebra.TensorProduct.includeRight

@[simp] theorem cechUnitBaseChangeMap_tmul (s t : S) :
    cechUnitBaseChangeMap R S A (s ⊗ₜ[R] t) =
      ((1 : A) ⊗ₜ[R] s) ⊗ₜ[A] ((1 : A) ⊗ₜ[R] t) := by
  simp [cechUnitBaseChangeMap]

/-- The pullback map on triple-overlap functions. -/
def cechUnitBaseChangeTripleMap :
    S ⊗[R] (S ⊗[R] S) →ₐ[R]
      (A ⊗[R] S) ⊗[A] ((A ⊗[R] S) ⊗[A] (A ⊗[R] S)) :=
  Algebra.TensorProduct.lift
    (((Algebra.TensorProduct.includeLeft : (A ⊗[R] S) →ₐ[A]
      (A ⊗[R] S) ⊗[A] ((A ⊗[R] S) ⊗[A] (A ⊗[R] S))).restrictScalars R).comp
        (Algebra.TensorProduct.includeRight : S →ₐ[R] A ⊗[R] S))
    (((Algebra.TensorProduct.includeRight :
      ((A ⊗[R] S) ⊗[A] (A ⊗[R] S)) →ₐ[A]
        (A ⊗[R] S) ⊗[A] ((A ⊗[R] S) ⊗[A] (A ⊗[R] S))).restrictScalars R).comp
          (cechUnitBaseChangeMap R S A))
    (fun _ _ => @Commute.all
      ((A ⊗[R] S) ⊗[A] ((A ⊗[R] S) ⊗[A] (A ⊗[R] S))) _ _ _)

@[simp] theorem cechUnitBaseChangeTripleMap_tmul (s : S) (z : S ⊗[R] S) :
    cechUnitBaseChangeTripleMap R S A (s ⊗ₜ[R] z) =
      ((1 : A) ⊗ₜ[R] s) ⊗ₜ[A] (cechUnitBaseChangeMap R S A z) := by
  simp [cechUnitBaseChangeTripleMap, Algebra.TensorProduct.tmul_mul_tmul]

theorem cechUnitBaseChange_diagonal (z : S ⊗[R] S) :
    Algebra.TensorProduct.lmul' A (cechUnitBaseChangeMap R S A z) =
      (Algebra.TensorProduct.includeRight : S →ₐ[R] A ⊗[R] S)
        (Algebra.TensorProduct.lmul' R z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s t => simp [Algebra.TensorProduct.tmul_mul_tmul]

theorem cechUnitBaseChange_edge12 (z : S ⊗[R] S) :
    cechUnitBaseChangeTripleMap R S A (cechUnit12 R S z) =
      cechUnit12 A (A ⊗[R] S) (cechUnitBaseChangeMap R S A z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s t => simp [cechUnit12, Algebra.TensorProduct.one_def]

theorem cechUnitBaseChange_edge13 (z : S ⊗[R] S) :
    cechUnitBaseChangeTripleMap R S A (cechUnit13 R S z) =
      cechUnit13 A (A ⊗[R] S) (cechUnitBaseChangeMap R S A z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s t => simp [cechUnit13, Algebra.TensorProduct.one_def]

theorem cechUnitBaseChange_edge23 (z : S ⊗[R] S) :
    cechUnitBaseChangeTripleMap R S A (cechUnit23 R S z) =
      cechUnit23 A (A ⊗[R] S) (cechUnitBaseChangeMap R S A z) := by
  simp [cechUnit23, Algebra.TensorProduct.one_def]

/-- Base change of the normalized overlap unit and its equations. -/
def CechUnitCocycle.baseChange (g : CechUnitCocycle R S) :
    CechUnitCocycle A (A ⊗[R] S) where
  unit := Units.map (cechUnitBaseChangeMap R S A).toMonoidHom g.unit
  diagonal := by
    change Algebra.TensorProduct.lmul' A
      (cechUnitBaseChangeMap R S A (g.unit : S ⊗[R] S)) = 1
    rw [cechUnitBaseChange_diagonal, g.diagonal, map_one]
  cocycle := by
    change cechUnit13 A (A ⊗[R] S) (cechUnitBaseChangeMap R S A (g.unit : S ⊗[R] S)) =
      cechUnit12 A (A ⊗[R] S) (cechUnitBaseChangeMap R S A (g.unit : S ⊗[R] S)) *
        cechUnit23 A (A ⊗[R] S) (cechUnitBaseChangeMap R S A (g.unit : S ⊗[R] S))
    rw [← cechUnitBaseChange_edge13, ← cechUnitBaseChange_edge12,
      ← cechUnitBaseChange_edge23, ← map_mul, g.cocycle]

@[simp] theorem CechUnitCocycle.baseChange_unit (g : CechUnitCocycle R S) :
    ((g.baseChange R S A).unit : (A ⊗[R] S) ⊗[A] (A ⊗[R] S)) =
      cechUnitBaseChangeMap R S A (g.unit : S ⊗[R] S) := rfl

end Ladic
