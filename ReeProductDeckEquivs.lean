/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeProductDeckGenerators
import ReeGaussSignedAction
import Ladic.UnitGaussCoupledSignAction

/-! The two product deck maps as ring equivalences, and the identity
action on Gauss coefficients. -/

noncomputable section
namespace Ree.LaurentTower
open Ladic Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {L : Type} [Field L] [CharP L 3] (n : ℕ) (s : L)
local notation "AFF" => OriginalLocalFourierProductAlgebra n s
local notation "PR" => QuadraticLocalCurveAlgebra n s

def originalProductCubicDeckEquiv (d : ZMod 3) : AFF ≃+* AFF :=
  (Algebra.TensorProduct.congr (primeASDeckEquiv 3 (descentPhase n s) d)
    (AlgEquiv.refl : OriginalLocalFourierQuadraticAlgebra s ≃ₐ[L[X]]
      OriginalLocalFourierQuadraticAlgebra s)).toRingEquiv

theorem originalProductCubicDeckEquiv_hom (d : ZMod 3) :
    (originalProductCubicDeckEquiv n s d).toRingHom =
      (originalLocalFourierCubicTensorDeck n s (Multiplicative.ofAdd d)).toRingHom := rfl

def originalProductQuadraticDeckEquiv (hs : s ≠ 0) : AFF ≃+* AFF := by
  letI := quadraticCurveQuotientAlgebra n s
  let E := (originalLocalFourierProductCurveEquiv n s hs).toRingEquiv
  exact E.trans ((quadraticLocalCurveReflection n s).toRingEquiv.trans E.symm)

theorem originalProductQuadraticDeckEquiv_hom (hs : s ≠ 0) :
    (originalProductQuadraticDeckEquiv n s hs).toRingHom =
      (originalLocalFourierQuadraticTensorReflection n s).toRingHom := by
  letI := quadraticCurveQuotientAlgebra n s
  let E := originalLocalFourierProductCurveEquiv n s hs
  apply RingHom.ext
  intro x
  apply E.injective
  have h := AlgHom.congr_fun (originalLocalFourierProductCurveEquiv_reflection n s hs) x
  change E (originalLocalFourierQuadraticTensorReflection n s x) =
    quadraticLocalCurveReflection n s (E x) at h
  change E (E.symm (quadraticLocalCurveReflection n s (E x))) =
    E (originalLocalFourierQuadraticTensorReflection n s x)
  rw [E.apply_symm_apply, h]

theorem reeGaussSignedIdentity (v : Valuation L NNReal) (x : unitGaussCompletion v) :
    reeGaussSignedAction v (RingEquiv.refl L) (fun _ => rfl) false x = x :=
  unitGaussCoupledCompletion_involutive v (RingEquiv.refl L) (fun _ => rfl) (fun _ => rfl) x

end Ree.LaurentTower
