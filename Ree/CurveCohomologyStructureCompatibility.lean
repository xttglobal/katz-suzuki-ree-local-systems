/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.CurveCohomologyStructure
public import Ree.ReeCurveGluing
import all Ree.CurveCohomologyStructure
import all Ree.CurveCohomologySchemeInterface

public section
namespace Ree.InfinityChart
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] [CharP K 3]

private theorem properCubicStructure_heq_proof (n : ℕ) (s : K) (hs : s ≠ 0) :
    HEq (properCubicStructure n s hs) (gluedStructure n s hs) :=
  heq_of_eq (Category.id_comp (gluedStructure n s hs))

theorem properCubicStructure_heq (n : ℕ) (s : K) (hs : s ≠ 0) :
    HEq (properCubicStructure n s hs) (gluedStructure n s hs) :=
  properCubicStructure_heq_proof n s hs

end Ree.InfinityChart
