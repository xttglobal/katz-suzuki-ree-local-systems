/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.CurveCohomologySchemeInterface
public import Mathlib.Algebra.CharP.Basic
import Ree.CurveCohomologySchemeCompatibility

/-! The structural map of the proper auxiliary curve to its coefficient field. -/

public noncomputable section
namespace Ree.InfinityChart
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] [CharP K 3]

def properCubicStructure (n : ℕ) (s : K) (hs : s ≠ 0) :
    properCubicScheme n s hs ⟶ Spec (.of K) :=
  eqToHom (properCubicScheme_eq n s hs) ≫ gluedStructure n s hs

theorem properCubicPrimeUnit (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ3 : ℓ ≠ 3) :
    IsUnit (ℓ : K) :=
  isUnit_iff_ne_zero.mpr (CharP.cast_ne_zero_of_ne_of_prime K hℓ hℓ3.symm)

end Ree.InfinityChart
