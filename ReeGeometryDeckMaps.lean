/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeGeometryFibre
import Ree.OriginalLocalFourierProductCubicAction
import Ree.OriginalLocalFourierProductReflection

/-! The proper compact pair deck maps are the tensor factor actions on the
original affine open. -/

noncomputable section
namespace Ree.LaurentTower

open Ladic Polynomial CategoryTheory AlgebraicGeometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {L : Type} [Field L] [CharP L 3] (n : ℕ) (s : L) (hs : s ≠ 0)

local notation "A" => OriginalLocalFourierProductAlgebra n s
local notation "B" => QuadraticLocalCurveAlgebra n s

private theorem conjugatedSpecDeck (i : A ≃+* B) (a : A →+* A) (b : B →+* B)
    (h : i.toRingHom.comp a = b.comp i.toRingHom) :
    Spec.map (CommRingCat.ofHom i.symm.toRingHom) ≫ Spec.map (CommRingCat.ofHom b) ≫
      Spec.map (CommRingCat.ofHom i.toRingHom) = Spec.map (CommRingCat.ofHom a) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg (fun f : CommRingCat.of A ⟶ CommRingCat.of A => Spec.map f)
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change i.symm (b (i x)) = a x
  have he : i (a x) = b (i x) := RingHom.congr_fun h x
  rw [← he]
  exact i.symm_apply_apply _

theorem originalGeometryFibreCubicDeck_affine (d : ZMod 3) :
    (originalGeometryFibreCubicDeck n s hs d).affine.hom =
      Spec.map (CommRingCat.ofHom
        (originalLocalFourierCubicTensorDeck n s (Multiplicative.ofAdd d)).toRingHom) := by
  letI := quadraticCurveQuotientAlgebra n s
  let i := (originalLocalFourierProductCurveEquiv n s hs).toRingEquiv
  exact conjugatedSpecDeck n s i _ _
    (originalLocalFourierProductCurveEquiv_cubic n s hs (Multiplicative.ofAdd d))

theorem originalGeometryFibreQuadraticDeck_affine :
    (originalGeometryFibreQuadraticDeck n s hs).affine.hom =
      Spec.map (CommRingCat.ofHom (originalLocalFourierQuadraticTensorReflection n s).toRingHom) := by
  letI := quadraticCurveQuotientAlgebra n s
  let i := (originalLocalFourierProductCurveEquiv n s hs).toRingEquiv
  have h := congrArg AlgHom.toRingHom (originalLocalFourierProductCurveEquiv_reflection n s hs)
  exact conjugatedSpecDeck n s i _ _ h

end Ree.LaurentTower
