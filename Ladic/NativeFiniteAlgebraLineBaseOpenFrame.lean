/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeFiniteOverLocalPicardTriviality
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.LocalProperties.Projective
import Mathlib.Algebra.Module.FinitePresentation

/-! An invertible module over a finite algebra has a frame on the
inverse image of a principal base neighborhood of every base prime.
Semilocality gives the localized frame; finite presentation lifts its
map and inverse, clearing an original base denominator. The output is
localized-module freeness, with no frame or base-open covering
hypothesis. -/
noncomputable section
namespace Ladic
open AlgebraicGeometry CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
  [hFinite : Module.Finite R S]
variable (M : Type*) [AddCommGroup M] [Module S M] [Module.Invertible S M]
include hFinite

theorem nativeFiniteAlgebraLine_baseOpenFrame (p : Ideal R) [p.IsPrime] :
    ∃ a ∉ p, Module.Free (Localization.Away (algebraMap R S a))
      (LocalizedModule.Away (algebraMap R S a) M) := by
  letI : Module.FinitePresentation S M := Module.finitePresentation_of_projective S M
  let T := Algebra.algebraMapSubmonoid S p.primeCompl
  let Rₚ := Localization.AtPrime p
  let Sₚ := Localization T
  let Mₚ := LocalizedModule T M
  letI : Module.Finite Rₚ Sₚ := Module.Finite.of_isLocalization R S p.primeCompl
  let e : Mₚ ≃ₗ[Sₚ] Sₚ := finiteOverLocal_invertibleEquiv Rₚ Sₚ Mₚ
  let f : S →ₗ[S] Sₚ := Algebra.linearMap S Sₚ
  let g : M →ₗ[S] Mₚ := LocalizedModule.mkLinearMap T M
  let ϕ : Sₚ →ₗ[S] Mₚ := e.symm.toLinearMap.restrictScalars S
  obtain ⟨φ, s, hs, _hsurj⟩ :=
    Module.exists_localizedMap_surjective_of_surjective T f g
      (show Function.Surjective ϕ from e.symm.surjective)
  have hbij : Function.Bijective (IsLocalizedModule.map T f g φ) := by
    simpa only [hs] using!
      ((Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units g s)).comp e.symm.bijective
  obtain ⟨t, ht, haway⟩ := exists_bijective_map_powers T f g φ hbij
  change ∃ a, a ∈ p.primeCompl ∧ algebraMap R S a = t at ht
  obtain ⟨a, ha, rfl⟩ := ht
  letI : Module.Free (Localization.Away (algebraMap R S a))
      (LocalizedModule.Away (algebraMap R S a) S) :=
    Module.free_of_isLocalizedModule (Submonoid.powers (algebraMap R S a))
      (LocalizedModule.mkLinearMap (Submonoid.powers (algebraMap R S a)) S)
  exact ⟨a, ha, Module.Free.of_equiv (LinearEquiv.ofBijective
    (LocalizedModule.map (Submonoid.powers (algebraMap R S a)) φ)
    (haway (algebraMap R S a) dvd_rfl))⟩

end Ladic
