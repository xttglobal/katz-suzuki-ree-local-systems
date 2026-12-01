/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# The coaction determined by a unit Čech cocycle

The inputs are a unit of `S ⊗[R] S`, its diagonal normalization, and its
ordinary three-factor cocycle equation. The resulting linear map is `s ↦
(s ⊗ 1) g`.
-/

@[expose] public noncomputable section

namespace Ladic

open TensorProduct

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]

/-- Pullback to the first and third factors of the triple overlap. -/
def cechUnit13 : S ⊗[R] S →ₐ[S] S ⊗[R] (S ⊗[R] S) :=
  Algebra.TensorProduct.map (AlgHom.id S S)
    (Algebra.TensorProduct.includeRight : S →ₐ[R] S ⊗[R] S)

/-- Pullback to the first and second factors of the triple overlap. -/
def cechUnit12 : S ⊗[R] S →ₐ[S] S ⊗[R] (S ⊗[R] S) :=
  Algebra.TensorProduct.map (AlgHom.id S S)
    (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] S)

/-- Pullback to the second and third factors of the triple overlap. -/
def cechUnit23 : S ⊗[R] S →ₐ[R] S ⊗[R] (S ⊗[R] S) :=
  Algebra.TensorProduct.includeRight

/-- A normalized rank-one Čech descent datum for the algebra `R → S`. -/
structure CechUnitCocycle where
  unit : (S ⊗[R] S)ˣ
  diagonal : Algebra.TensorProduct.lmul' R (unit : S ⊗[R] S) = 1
  cocycle : cechUnit13 R S (unit : S ⊗[R] S) =
    cechUnit12 R S (unit : S ⊗[R] S) * cechUnit23 R S (unit : S ⊗[R] S)

/-- The scalar-linear coaction defined by a unit on the double overlap. -/
def cechUnitCoaction (g : (S ⊗[R] S)ˣ) : S →ₗ[S] S ⊗[R] S :=
  LinearMap.toSpanSingleton S (S ⊗[R] S) (g : S ⊗[R] S)

@[simp]
theorem cechUnitCoaction_one (g : (S ⊗[R] S)ˣ) :
    cechUnitCoaction R S g 1 = (g : S ⊗[R] S) :=
  LinearMap.toSpanSingleton_apply_one S (S ⊗[R] S) _

theorem cechUnitCoaction_apply (g : (S ⊗[R] S)ˣ) (s : S) :
    cechUnitCoaction R S g s = (s ⊗ₜ[R] (1 : S)) * (g : S ⊗[R] S) :=
  Algebra.smul_def s (g : S ⊗[R] S)

/-- Applying the coaction to the second tensor factor multiplies by the
transition unit on factors two and three. -/
theorem cechUnitCoaction_tensor (g : (S ⊗[R] S)ˣ) (x : S ⊗[R] S) :
    AlgebraTensorModule.lTensor S S ((cechUnitCoaction R S g).restrictScalars R) x =
      cechUnit12 R S x * cechUnit23 R S (g : S ⊗[R] S) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_mul]
  | tmul a b =>
      change a ⊗ₜ[R] (cechUnitCoaction R S g b) =
        (a ⊗ₜ[R] (b ⊗ₜ[R] (1 : S))) * (1 ⊗ₜ[R] (g : S ⊗[R] S))
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, cechUnitCoaction_apply]

private theorem cechMultiplication_apply (x : S ⊗[R] S) :
    (Algebra.TensorProduct.lmul'' R).toLinearMap x =
      Algebra.TensorProduct.lmul' R x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => rfl

/-- Diagonal normalization is exactly the counit law. -/
theorem cechUnitCoaction_counit (g : CechUnitCocycle R S) :
    (Algebra.TensorProduct.lmul'' R).toLinearMap.comp
      (cechUnitCoaction R S g.unit) = LinearMap.id := by
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, cechUnitCoaction_one, LinearMap.id_apply]
  exact (cechMultiplication_apply R S (g.unit : S ⊗[R] S)).trans g.diagonal

/-- The three-factor Čech equation gives coassociativity of the linear
coaction. Both sides are checked on the generator of the free line. -/
theorem cechUnitCoaction_coassoc (g : CechUnitCocycle R S) :
    (cechUnit13 R S).toLinearMap.comp (cechUnitCoaction R S g.unit) =
      (AlgebraTensorModule.lTensor S S
        ((cechUnitCoaction R S g.unit).restrictScalars R)).comp
          (cechUnitCoaction R S g.unit) := by
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, cechUnitCoaction_one, cechUnitCoaction_tensor]
  exact g.cocycle

end Ladic
