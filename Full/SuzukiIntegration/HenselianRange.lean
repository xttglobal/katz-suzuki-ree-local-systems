/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.Mathlib.GrossHenselian

/-! `closure_henselian_range` (`SuzukiGrossValuedClosure.lean`) without
`CompleteValuationTheory`, through `closure_henselian_subfield_free`. -/
noncomputable section
namespace Suzuki.GrossMonodromy
set_option autoImplicit false

theorem closure_henselian_range_free (n : ℕ) (C : GeometricValuedClosure (grossBaseValue n))
    {L : Type} [Field L] [Algebra (LaurentSeries GeometricConstants) L]
    [FiniteDimensional (LaurentSeries GeometricConstants) L]
    (i : L →ₐ[LaurentSeries GeometricConstants] C.Ω) :
    HenselianLocalRing (C.value.comap i.fieldRange.val.toRingHom).valuationSubring := by
  letI : FiniteDimensional (LaurentSeries GeometricConstants) i.fieldRange :=
    Module.Finite.of_surjective i.equivFieldRange.toLinearMap i.equivFieldRange.surjective
  exact closure_henselian_subfield_free n C i.fieldRange

end Suzuki.GrossMonodromy

#print axioms Suzuki.GrossMonodromy.closure_henselian_range_free
