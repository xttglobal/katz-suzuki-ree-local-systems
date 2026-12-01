/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymProjectiveCover
import ReePrymAffineNormalization
import Mathlib.RingTheory.Algebraic.Integral

/-! The function-field map of the finite projective cover is the
degree-two extension induced by its two affine equations. -/
noncomputable section
namespace Ree.DefiningField.PrymModel
open AlgebraicGeometry CategoryTheory Polynomial Ladic
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {k : Type} [Field k] [CharP k 3] (f : k[X])
local notation "Q" => RatFunc k
local notation "big" => f.comp (X^2)
local notation "A" => PrimeASAlgebra 3 f
local notation "A₂" => PrimeASAlgebra 3 big
local notation "F" => prymCubicField f
local notation "G" => prymCubicField big
private abbrev inc (p : k[X]) := (primeASBaseChangeHom 3 (B := RatFunc k) p).toRingHom

theorem prymField_affine_square :
    (prymSquareFieldMap k f).comp (inc f) = (inc big).comp (prymSquareHom f).toRingHom := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro p
    change prymSquareFieldMap k f (primeASBaseChangeHom 3 (B := Q) f (algebraMap k[X] A p)) =
      primeASBaseChangeHom 3 (B := Q) big (prymSquareHom f (algebraMap k[X] A p))
    rw [AlgHom.commutes]
    change prymSquareFieldMap k f (algebraMap Q F (algebraMap k[X] Q p)) = _
    rw [prymSquareFieldMap_polynomial]
    have hp : prymSquareHom f (algebraMap k[X] A p) = algebraMap k[X] A₂ (p.comp (X^2)) := by
      simp only [prymSquareHom, AdjoinRoot.algebraMap_eq, AdjoinRoot.liftAlgHom_of]
      rfl
    rw [hp]
    rw [AlgHom.commutes]
    rfl
  · change prymSquareFieldMap k f (primeASBaseChangeHom 3 (B := Q) f (primeASGenerator 3 f)) =
      primeASBaseChangeHom 3 (B := Q) big (prymSquareHom f (primeASGenerator 3 f))
    rw [primeASBaseChangeHom_generator, prymSquareFieldMap_root]
    have hy : prymSquareHom f (primeASGenerator 3 f) = primeASGenerator 3 big := by
      simp [prymSquareHom, primeASGenerator]
    rw [hy, primeASBaseChangeHom_generator]

theorem prymSquareField_degree (pos : 0 < f.natDegree) (prime : ¬3 ∣ f.natDegree) :
    letI := (prymSquareFieldMap k f).toAlgebra
    Module.finrank F G = 2 := by
  have pos' : 0 < (big).natDegree := by rw [natDegree_comp, natDegree_X_pow]; omega
  have prime' : ¬3 ∣ (big).natDegree := by
    rw [natDegree_comp, natDegree_X_pow]
    exact fun h => ((Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp h).elim prime (by decide)
  letI : IsDomain A := cubicPrimeToDegree_affine_isDomain f pos prime
  letI : IsDomain A₂ := cubicPrimeToDegree_affine_isDomain big pos' prime'
  letI : Algebra A F := (inc f).toAlgebra
  letI : Algebra A₂ G := (inc big).toAlgebra
  letI : IsFractionRing A F := affineGenericFraction f pos prime
  letI : IsFractionRing A₂ G := affineGenericFraction big pos' prime'
  letI : Algebra A A₂ := (prymSquareHom f).toRingHom.toAlgebra
  letI : Algebra F G := (prymSquareFieldMap k f).toAlgebra
  letI : Algebra A G := ((inc big).comp (prymSquareHom f).toRingHom).toAlgebra
  letI : IsScalarTower A A₂ G := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower A F G := IsScalarTower.of_algebraMap_eq' (prymField_affine_square f).symm
  obtain ⟨free, finite, rank⟩ := prymSquare_finite_free f
  letI : Module.Free A A₂ := free
  letI : Module.Finite A A₂ := finite
  exact (Algebra.IsAlgebraic.finrank_of_isFractionRing A F A₂ G).trans rank

end Ree.DefiningField.PrymModel
