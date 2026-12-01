/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.TraceDualLocalizationSpan

/-! Trace-dual different ideals commute with simultaneous localization of a
finite Dedekind normalization. The proof uses the fraction fields. -/
@[expose] public noncomputable section
namespace Ladic
open Algebra Module Submodule
open scoped nonZeroDivisors
set_option backward.isDefEq.respectTransparency false

section FractionalExtension
variable {B B' L : Type*} [CommRing B] [IsDomain B] [CommRing B'] [IsDomain B'] [Field L]
  [Algebra B B'] [Algebra B L] [Algebra B' L] [IsScalarTower B B' L]
  [IsFractionRing B L] [IsFractionRing B' L] [Module.IsTorsionFree B B']

/-- Extension in the same fraction field uses the identity field map, even for localization. -/
theorem fractionalIdeal_extended_same_fractionField (I : FractionalIdeal B⁰ L) :
    (FractionalIdeal.extendedHom L B' I : Submodule B' L) =
      Submodule.span B' (I : Set L) := by
  have hf : B⁰ ≤ Submonoid.comap (algebraMap B B') (B')⁰ :=
    nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (FaithfulSMul.algebraMap_injective B B')
  have hm : IsLocalization.map (S := L) L (algebraMap B B') hf = RingHom.id L := by
    apply IsLocalization.ringHom_ext B⁰
    ext b
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [IsLocalization.map_eq, ← IsScalarTower.algebraMap_apply B B' L]
  change (FractionalIdeal.extended L hf I : Submodule B' L) = _
  rw [FractionalIdeal.coe_extended_eq_span, hm, RingHom.coe_id, Set.image_id]

end FractionalExtension

variable {A A' B B' K L : Type*}
  [CommRing A] [CommRing A'] [CommRing B] [CommRing B'] [Field K] [Field L]
  [IsDomain A] [IsDomain A'] [IsDedekindDomain B] [IsDedekindDomain B']
  [IsIntegrallyClosed A] [IsIntegrallyClosed A']
  [Algebra A A'] [Algebra A B] [Algebra A B'] [Algebra B B'] [Algebra A' B']
  [IsScalarTower A B B'] [IsScalarTower A A' B']
  [Algebra A K] [Algebra A' K] [IsScalarTower A A' K]
  [Algebra A L] [Algebra A' L] [Algebra B L] [Algebra B' L] [Algebra K L]
  [IsScalarTower A B L] [IsScalarTower A K L] [IsScalarTower A A' L]
  [IsScalarTower A' B' L] [IsScalarTower A' K L] [IsScalarTower B B' L]
  [IsFractionRing A K] [IsFractionRing A' K] [IsFractionRing B L] [IsFractionRing B' L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]
  [IsIntegralClosure B A L] [IsIntegralClosure B' A' L]
  [Module.Finite A B] [Module.IsTorsionFree A B] [Module.IsTorsionFree A' B']
  [Module.IsTorsionFree B B'] (M : Submonoid A) [IsLocalization M A']
  [IsLocalization (Algebra.algebraMapSubmonoid B M) B']

include M in
theorem nativeTraceDual_one_baseLocalization :
    FractionalIdeal.extendedHom L B' (FractionalIdeal.dual A K (1 : FractionalIdeal B⁰ L)) =
      FractionalIdeal.dual A' K (1 : FractionalIdeal (B')⁰ L) := by
  apply FractionalIdeal.coeToSubmodule_injective
  change (FractionalIdeal.extendedHom L B'
    (FractionalIdeal.dual A K (1 : FractionalIdeal B⁰ L)) : Submodule B' L) =
      (FractionalIdeal.dual A' K (1 : FractionalIdeal (B')⁰ L) : Submodule B' L)
  rw [fractionalIdeal_extended_same_fractionField, FractionalIdeal.coe_dual_one]
  change Submodule.span B'
    ((FractionalIdeal.dual A K (1 : FractionalIdeal B⁰ L) : Submodule B L) : Set L) = _
  rw [FractionalIdeal.coe_dual_one]
  exact (traceDual_one_baseLocalization_span (A' := A') (B := B) (B' := B') M).symm

include M K L in
/-- Equality of ideals, rather than equality of support or only of numerical length. -/
theorem differentIdeal_baseLocalization :
    (differentIdeal A B).map (algebraMap B B') = differentIdeal A' B' := by
  apply (FractionalIdeal.coeIdeal_inj (K := L)).mp
  rw [← FractionalIdeal.extendedHom_coeIdeal_eq_map (K := L) (L := L) (B := B'), coeIdeal_differentIdeal A K L B,
    coeIdeal_differentIdeal A' K L B', map_inv₀,
    nativeTraceDual_one_baseLocalization (A := A) (A' := A')
      (B := B) (B' := B') (K := K) (L := L) M]

end Ladic
