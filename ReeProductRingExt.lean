/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeGeometryGenerators

/-! Maps from the original local cover are determined by its polynomial
input and its two root coordinates. -/

noncomputable section
namespace Ree.LaurentTower
open Polynomial Ladic
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {L T : Type} [Field L] [CharP L 3] [CommRing T] (n : ℕ) (s : L)
local notation "A" => OriginalLocalFourierProductAlgebra n s

theorem originalReeProductRingHom_ext (f g : A →+* T)
    (hbase : f.comp (algebraMap L[X] A) = g.comp (algebraMap L[X] A))
    (hX : f ((1 : LocalQuotientCurveAlgebra n s) ⊗ₜ[L[X]] quadraticKummerGenerator (C s * X)) =
      g ((1 : LocalQuotientCurveAlgebra n s) ⊗ₜ[L[X]] quadraticKummerGenerator (C s * X)))
    (hY : f ((localQuotientCurveY n s) ⊗ₜ[L[X]] (1 : OriginalLocalFourierQuadraticAlgebra s)) =
      g ((localQuotientCurveY n s) ⊗ₜ[L[X]] (1 : OriginalLocalFourierQuadraticAlgebra s))) :
    f = g := by
  apply Algebra.TensorProduct.ringHom_ext
  · apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro p
      exact RingHom.congr_fun hbase p
    · exact hY
  · apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro p
      let inc : OriginalLocalFourierQuadraticAlgebra s →ₐ[L[X]] A :=
        Algebra.TensorProduct.includeRight
      have hp := inc.commutes p
      change ((1 : LocalQuotientCurveAlgebra n s) ⊗ₜ[L[X]]
          (algebraMap L[X] (OriginalLocalFourierQuadraticAlgebra s) p)) = algebraMap L[X] A p at hp
      change f ((1 : LocalQuotientCurveAlgebra n s) ⊗ₜ[L[X]]
        algebraMap L[X] (OriginalLocalFourierQuadraticAlgebra s) p) =
        g ((1 : LocalQuotientCurveAlgebra n s) ⊗ₜ[L[X]]
          algebraMap L[X] (OriginalLocalFourierQuadraticAlgebra s) p)
      rw [hp]
      exact RingHom.congr_fun hbase p
    · exact hX

end Ree.LaurentTower
