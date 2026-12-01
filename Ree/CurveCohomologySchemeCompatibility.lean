/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.CurveCohomologySchemeInterface
public import Ree.ReeCurveGluing
import all Ree.CurveCohomologySchemeInterface

public section
namespace Ree.InfinityChart
variable {K : Type} [Field K] [CharP K 3]

private theorem properCubicScheme_eq_proof (n : ℕ) (s : K) (hs : s ≠ 0) :
    properCubicScheme n s hs = gluedCurve n s hs := rfl

theorem properCubicScheme_eq (n : ℕ) (s : K) (hs : s ≠ 0) :
    properCubicScheme n s hs = gluedCurve n s hs := properCubicScheme_eq_proof n s hs

end Ree.InfinityChart
