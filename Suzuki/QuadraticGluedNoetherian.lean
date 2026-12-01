/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.QuadraticGluedFiniteType
import Mathlib.AlgebraicGeometry.Noetherian

/-! Noetherianity and quasi-separatedness of the glued curve. -/

namespace Suzuki

open AlgebraicGeometry

universe u

variable {K : Type u} [Field K]

theorem quadraticGluedCurve_isLocallyNoetherian (n : ℕ) :
    IsLocallyNoetherian (quadraticGluedCurve (K := K) n) := by
  haveI := quadraticGluedCurveStructureMap_locallyOfFiniteType (K := K) n
  exact LocallyOfFiniteType.isLocallyNoetherian (quadraticGluedCurveStructureMap (K := K) n)

theorem quadraticGluedCurve_isNoetherian (n : ℕ) :
    IsNoetherian (quadraticGluedCurve (K := K) n) := by
  haveI := quadraticGluedCurve_isLocallyNoetherian (K := K) n
  haveI := quadraticGluedCurve_compactSpace (K := K) n
  exact ⟨⟩

theorem quadraticGluedCurveStructureMap_quasiSeparated (n : ℕ) :
    QuasiSeparated (quadraticGluedCurveStructureMap (K := K) n) := by
  haveI := quadraticGluedCurve_isLocallyNoetherian (K := K) n
  infer_instance

end Suzuki
