/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.CurveCohomologyStructure
public import Ree.CurveCohomologySchemeCompatibility
import all Ree.CurveCohomologyStructure

/-! The original proper-curve structural map uses the same proved scheme
equality as transport of its deck action. This exposes only that
equality, without changing the original definition. -/

@[expose] public section
namespace Ree.InfinityChart
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] [CharP K 3]

private theorem properCubicStructure_transport_proof (n : ℕ) (s : K) (hs : s ≠ 0) :
    (eqToIso (properCubicScheme_eq n s hs)).hom ≫ gluedStructure n s hs =
      properCubicStructure n s hs := rfl

theorem properCubicStructure_transport (n : ℕ) (s : K) (hs : s ≠ 0) :
    (eqToIso (properCubicScheme_eq n s hs)).hom ≫ gluedStructure n s hs =
      properCubicStructure n s hs :=
  properCubicStructure_transport_proof n s hs

end Ree.InfinityChart
