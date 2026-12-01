/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalLaurentWildPoleAction
import Ree.OriginalLaurentTranslatedScalarPrimitives

/- The original three-equation tower claim: its Laurent base, degree and
coordinate actions, and every translated scalar root. -/
noncomputable section
namespace Ree.LaurentTower
open CoordinateChange
set_option autoImplicit false

theorem originalPoleBase_finiteDimensional (n : ℕ) :
    FiniteDimensional (OriginalPoleBase n) (Extension n) :=
  FiniteDimensional.of_finrank_pos
    ((originalPoleBase_degree n).symm ▸ pow_pos (q_pos n) 3)

theorem originalLaurentThreeEquationTower (n : ℕ) :
    FiniteDimensional (OriginalPoleBase n) (Extension n) ∧
    Module.finrank (OriginalPoleBase n) (Extension n) = q n ^ 3 ∧
    algebraMap (OriginalPoleBase n) (Extension n)
      ⟨HahnSeries.single (1 : ℤ) (1 : Constants n)⟩ = (pole n)⁻¹ ∧
    (∀ a : Constants n,
      algebraMap (OriginalPoleBase n) (Extension n) ⟨HahnSeries.C a⟩ =
        algebraMap (Base n) (Extension n) (HahnSeries.C a)) ∧
    IsSolution n (pole n) (coordinates n) ∧
    (∀ a b c : FiniteConstants n,
      map (originalPoleWildAutomorphism n a b c).toRingEquiv.toRingHom (coordinates n) =
        wild n (constantEmbedding n a) (constantEmbedding n b) (constantEmbedding n c)
          (coordinates n)) ∧
    (∀ eta : (FiniteConstants n)ˣ,
      map (tameAutomorphism n eta).toRingEquiv.toRingHom (coordinates n) =
        tame n (constantEmbedding n eta.val) (coordinates n)) ∧
    (∀ lam a : FiniteConstants n,
      originalLaurentTranslatedScalarPrimitive n lam a ^ 3 -
        originalLaurentTranslatedScalarPrimitive n lam a =
          constantEmbedding n lam *
            ((coordinates n).R + constantEmbedding n a) ^ (2 * h n) * pole n) :=
  ⟨originalPoleBase_finiteDimensional n, originalPoleBase_degree n,
    originalPoleBase_parameter n, originalPoleBase_constant n, equations n,
    originalPoleWildAutomorphism_coordinates n, tameAutomorphism_coordinates n,
    originalLaurentTranslatedScalarPrimitive_equation n⟩

end Ree.LaurentTower
