/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossValuedClosure
import Full.Mathlib.FiniteHenselian

/-!
# The library's use of `CompleteValuationTheory.finiteHenselian`, discharged

`Suzuki.GrossMonodromy.closure_henselian_subfield` (SuzukiGrossValuedClosure.lean) is the only use
of the `finiteHenselian` field. It is proved here with no `CompleteValuationTheory` argument, from
`LaurentComp.finiteHenselian_laurent`.
-/

noncomputable section

namespace Suzuki.GrossMonodromy

local notation "F" => LaurentSeries GeometricConstants

/-- `closure_henselian_subfield` without `std : CompleteValuationTheory`. -/
theorem closure_henselian_subfield_free (n : ℕ) (C : GeometricValuedClosure (grossBaseValue n))
    (D : IntermediateField F C.Ω) [FiniteDimensional F D] :
    HenselianLocalRing (C.value.comap D.val.toRingHom).valuationSubring :=
  LaurentComp.finiteHenselian_laurent D (grossBaseValue n) (grossBaseValue_equiv n).symm _
    (fun x => C.restrictValue x)

end Suzuki.GrossMonodromy

#print axioms Suzuki.GrossMonodromy.closure_henselian_subfield_free
