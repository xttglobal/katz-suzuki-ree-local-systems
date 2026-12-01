/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.RingTheory.LocalProperties.Reduced
public import Mathlib.RingTheory.Flat.Localization

@[expose] public section
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (R : Type*) [CommRing R] [IsReduced R] [Ring.KrullDimLE 0 R]

/-- Every prime localization of a reduced zero-dimensional ring is a field. -/
theorem reduced_zero_atPrime_isField (p : Ideal R) [p.IsPrime] :
    IsField (Localization.AtPrime p) := by
  haveI := Ring.KrullDimLE.of_isLocalization p
    (Ideal.mem_minimalPrimes_of_krullDimLE_zero p) (Localization.AtPrime p)
  exact Ring.KrullDimLE.isField_of_isReduced

/-- A reduced zero-dimensional commutative ring is absolutely flat:
every module, in any universe, is flat. -/
theorem reduced_zero_flat (M : Type*) [AddCommGroup M] [Module R M] : Module.Flat R M := by
  apply Module.flat_of_localized_maximal
  intro p hp
  letI := (reduced_zero_atPrime_isField R p).toField
  haveI : Module.Flat R (Localization.AtPrime p) := IsLocalization.flat _ p.primeCompl
  exact Module.Flat.trans R (Localization.AtPrime p) (LocalizedModule p.primeCompl M)

end Ladic
