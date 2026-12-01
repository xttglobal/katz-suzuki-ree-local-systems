/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeChartModels
import Ladic.QuadraticASProperSpecialFiberOpen

/-! Exact Gaussian presentation of the origin residue algebra. The variable
of the residual input line is eliminated using the quadratic equation. -/
noncomputable section
namespace Ree.LaurentTower

open Ladic Polynomial CategoryTheory AlgebraicGeometry
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000

variable (k : Type) [Field k]
local notation "Q" => QuadraticKummerAlgebra (X : k[X])
local notation "qpoly" => quadraticKummerPolynomial (X : k[X])

private def originKummerEliminate : Q →+* k[X] :=
  AdjoinRoot.lift (f := qpoly) (Polynomial.compRingHom (X^2)) X
    (by rw [quadraticKummerPolynomial_eval₂]; simp [coe_compRingHom_apply])

private def originKummerIntroduce : k[X] →+* Q :=
  Polynomial.eval₂RingHom (algebraMap k Q) (quadraticKummerGenerator (X : k[X]))

private theorem originKummerEliminate_parameter (p : k[X]) :
    originKummerEliminate k (AdjoinRoot.of qpoly p) = p.comp (X^2) := by
  exact AdjoinRoot.lift_of _

private theorem originKummerEliminate_root :
    originKummerEliminate k (quadraticKummerGenerator (X : k[X])) = X :=
  AdjoinRoot.lift_root _

private theorem originKummerIntroduce_root :
    originKummerIntroduce k X = quadraticKummerGenerator (X : k[X]) := by
  unfold originKummerIntroduce
  exact eval₂_X _ _

private theorem originKummerIntroduce_constants (x : k) :
    originKummerIntroduce k (C x) = AdjoinRoot.of qpoly (C x) := by
  unfold originKummerIntroduce
  exact eval₂_C _ _

/-- The quadratic residue cover of the original origin coordinate is the
polynomial line in its Kummer root. -/
def originKummerElimination : Q ≃ₐ[k] k[X] := by
  let f := originKummerEliminate k
  let g := originKummerIntroduce k
  have hfg : f.comp g = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro x
      change f (g (C x)) = C x
      rw [originKummerIntroduce_constants, originKummerEliminate_parameter, C_comp]
    · change f (g X) = X
      rw [originKummerIntroduce_root, originKummerEliminate_root]
  have hgf : g.comp f = RingHom.id _ := by
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro x
        change g (f (AdjoinRoot.of qpoly (C x))) = AdjoinRoot.of qpoly (C x)
        rw [originKummerEliminate_parameter, C_comp, originKummerIntroduce_constants]
      · change g (f (AdjoinRoot.of qpoly X)) = AdjoinRoot.of qpoly X
        rw [originKummerEliminate_parameter, X_comp, map_pow, originKummerIntroduce_root,
          quadraticKummerGenerator_equation]
        rfl
    · change g (f (quadraticKummerGenerator (X : k[X]))) = quadraticKummerGenerator _
      rw [originKummerEliminate_root, originKummerIntroduce_root]
  refine AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom f g hfg hgf) (fun x => ?_)
  change f (AdjoinRoot.of qpoly (C x)) = C x
  rw [originKummerEliminate_parameter, C_comp]

/-- Eliminating W in the origin residue model gives Y³−Y=Z². -/
def originResidueGaussianEquiv : OriginResidue k ≃ₐ[k] QuadraticASCurveAlgebra k := by
  let R := k[X]
  let A := PrimeASAlgebra 3 (X : R)
  let f := algebraMap R Q (X : R)
  have hf : originKummerElimination k f = X^2 := by
    change originKummerEliminate k (AdjoinRoot.of qpoly X) = X^2
    rw [originKummerEliminate_parameter, X_comp]
  exact ((Algebra.TensorProduct.comm R A Q).restrictScalars k).trans
    (((primeASBaseChangeEquiv 3 (X : R)).restrictScalars k).trans
      (AdjoinRoot.mapAlgEquiv (originKummerElimination k) (primeASPolynomial 3 f)
        (primeASPolynomial 3 (X^2 : R)) (by
          simp only [primeASPolynomial, Polynomial.map_sub, Polynomial.map_pow,
            Polynomial.map_X, Polynomial.map_C]
          change Associated ((X : R[X]) ^ 3 - X - C (originKummerElimination k f))
            (X ^ 3 - X - C (X^2 : R))
          rw [hf])))

local notation "R" => k[X]
local notation "AC" => PrimeASAlgebra 3 (X : R)

/-- The Gaussian abscissa is the quadratic generator after eliminating
the original integration variable. -/
theorem originResidueGaussianEquiv_X :
    originResidueGaussianEquiv k ((1 : AC) ⊗ₜ[R] quadraticKummerGenerator (X : R)) =
      quadraticASCurveX k := by
  have he : primeASBaseChangeEquiv 3 (B := Q) (X : R)
      (quadraticKummerGenerator (X : R) ⊗ₜ[R] (1 : AC)) =
        algebraMap Q (PrimeASAlgebra 3 (algebraMap R Q (X : R)))
          (quadraticKummerGenerator (X : R)) :=
    (primeASBaseChangeEquiv 3 (B := Q) (X : R)).commutes _
  simp only [originResidueGaussianEquiv, AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply,
    Algebra.TensorProduct.comm_tmul]
  rw [he]
  simp only [AdjoinRoot.algebraMap_eq, AdjoinRoot.coe_mapAlgEquiv,
    AdjoinRoot.map_of, quadraticASCurveX]
  exact congrArg (AdjoinRoot.of (primeASPolynomial 3 (X ^ 2 : R)))
    (originKummerEliminate_root k)

/-- The cubic coordinate is the original Artin–Schreier generator. -/
theorem originResidueGaussianEquiv_Y :
    originResidueGaussianEquiv k (primeASGenerator 3 (X : R) ⊗ₜ[R] (1 : Q)) =
      quadraticASCurveY k := by
  have he : primeASBaseChangeEquiv 3 (B := Q) (X : R)
      ((1 : Q) ⊗ₜ[R] primeASGenerator 3 (X : R)) =
        primeASGenerator 3 (algebraMap R Q (X : R)) :=
    primeASTensorForward_generator 3 (B := Q) (X : R)
  simp only [originResidueGaussianEquiv, AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply,
    Algebra.TensorProduct.comm_tmul]
  rw [he]
  simp only [quadraticASCurveY, primeASGenerator, AdjoinRoot.coe_mapAlgEquiv,
    AdjoinRoot.map_root]

end Ree.LaurentTower
