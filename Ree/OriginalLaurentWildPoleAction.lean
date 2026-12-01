/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalLaurentPoleBaseDegree
import Ree.OriginalLaurentWildTamePole
import Ladic.AlgEquivFixesAdjoinSingleton

noncomputable section
namespace Ree.LaurentTower
open CoordinateChange
set_option autoImplicit false

def originalPoleWildAutomorphism (n : ℕ) (a b c : FiniteConstants n) :
    Extension n ≃ₐ[OriginalPoleBase n] Extension n :=
  AlgEquiv.ofRingEquiv (f := (wildAutomorphism n a b c).toRingEquiv) (by
    intro x
    change wildAutomorphism n a b c
      ((originalPoleBaseToTame n x : tameInverseField n) : Extension n) = _
    exact Ladic.algEquivFixesAdjoinSingleton (wildAutomorphism n a b c) (pole n)⁻¹
      (by rw [map_inv₀, wildAutomorphism_pole]) _ (originalPoleBaseToTame n x).property)

theorem originalPoleWildAutomorphism_coordinates (n : ℕ) (a b c : FiniteConstants n) :
    map (originalPoleWildAutomorphism n a b c).toRingEquiv.toRingHom (coordinates n) =
      wild n (constantEmbedding n a) (constantEmbedding n b) (constantEmbedding n c)
        (coordinates n) :=
  wildAutomorphism_coordinates n a b c

end Ree.LaurentTower
