/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.KLMWildEmbedding
public import Ree.KLMTorus

@[expose] public section

/-! # Embedding the tower Borel in seven-dimensional matrices -/

namespace Ree

open Matrix ThreeGroup

variable (n : ℕ)

noncomputable def klmTameGL : (ReeField n)ˣ →* GL (Fin 7) (ReeField n) :=
  (klmTorusGL n).comp ((thetaUnit n).comp (thetaUnit n))

theorem klmCoordinates_scale (ζ : (ReeField n)ˣ) (g : ThreeGroup n (ReeField n)) :
    klmCoordinates n (scaleAut ζ g) =
      (reeTheta n ζ * (klmCoordinates n g).1,
       (ζ : ReeField n) * reeTheta n ζ * (klmCoordinates n g).2.1,
       (ζ : ReeField n) * (reeTheta n ζ)^2 * (klmCoordinates n g).2.2) := by
  apply Prod.ext
  · simp [klmCoordinates, scaleAut, scale, map_mul]
  · apply Prod.ext
    · change -((ζ : ReeField n)^(h n+1)*g.B) = (ζ : ReeField n)*reeTheta n ζ*(-g.B)
      rw [pow_succ, ← reeTheta_apply]
      ring
    · simp [klmCoordinates, scaleAut, scale, map_mul, pow_add, pow_two_h, ← reeTheta_apply]
      ring

theorem klmTame_covariance (ζ : (ReeField n)ˣ) (g : ThreeGroup n (ReeField n)) :
    klmTameGL n ζ * klmWildGL n g = klmWildGL n (scaleAut ζ g) * klmTameGL n ζ := by
  apply Units.ext
  change klmTorusMatrixHom n (thetaUnit n (thetaUnit n ζ)) * klmWildMatrixHom n g =
    klmWildMatrixHom n (scaleAut ζ g) * klmTorusMatrixHom n (thetaUnit n (thetaUnit n ζ))
  have hh := klmTorus_covariance n (thetaUnit n (thetaUnit n ζ))
    (klmCoordinates n g).1 (klmCoordinates n g).2.1 (klmCoordinates n g).2.2
  change klmTorusMatrixHom n _ * klmMatrix n _ _ _ = klmMatrix n _ _ _ * klmTorusMatrixHom n _
  rw [klmCoordinates_scale]
  simpa only [thetaUnit_val, reeTheta_twice_cube] using hh

noncomputable def klmBorelGL : BorelGroup n →* GL (Fin 7) (ReeField n) :=
  SemidirectProduct.lift (klmWildGL n) (klmTameGL n) (by
    intro ζ
    apply MonoidHom.ext
    intro g
    change klmWildGL n (scaleAut ζ g) = klmTameGL n ζ * klmWildGL n g * (klmTameGL n ζ)⁻¹
    rw [klmTame_covariance, mul_assoc, mul_inv_cancel, mul_one])

@[simp] theorem klmBorelGL_apply (g : BorelGroup n) :
    klmBorelGL n g = klmWildGL n g.left * klmTameGL n g.right := rfl

theorem klmBorelGL_injective : Function.Injective (klmBorelGL n) := by
  intro g h heq
  have ht := congrArg (fun x : GL (Fin 7) (ReeField n) => (x : Matrix (Fin 7) (Fin 7) (ReeField n)) 2 2) heq
  have hr : g.right = h.right := by
    apply Units.ext
    apply (reeTheta n).injective
    apply (reeTheta n).injective
    simpa [klmBorelGL_apply, klmTameGL, klmTorusGL, klmTorusMatrixHom,
      klmTorusWeights, klmWildMatrixHom, klmMatrix, Matrix.mul_diagonal] using ht
  apply SemidirectProduct.ext _ hr
  apply klmWildGL_injective n
  simp only [klmBorelGL_apply, hr] at heq
  exact mul_right_cancel heq

end Ree
