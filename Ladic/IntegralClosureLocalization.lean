/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

@[expose] public section

/-! Integral closure commutes with localization for specified integral
closure models inside one ambient ring. This avoids transporting through
two additional canonical integral-closure types. -/

namespace Ladic

theorem integralClosure_localization
    (R B C A F : Type*) [CommRing R] [CommRing B] [CommRing C] [CommRing A] [CommRing F]
    [Algebra R B] [Algebra R C] [Algebra R A] [Algebra R F]
    [Algebra B A] [Algebra B F] [Algebra C A] [Algebra C F] [Algebra A F]
    [IsScalarTower R B A] [IsScalarTower R B F] [IsScalarTower R C A]
    [IsScalarTower R C F] [IsScalarTower R A F] [IsScalarTower C A F]
    [IsIntegralClosure C R F] [IsIntegralClosure A B F]
    (M : Submonoid R) [IsLocalization M B] :
    IsLocalization (Algebra.algebraMapSubmonoid C M) A := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, m, hm, rfl⟩
    rw [← IsScalarTower.algebraMap_apply R C A, IsScalarTower.algebraMap_apply R B A]
    exact (IsLocalization.map_units B ⟨m, hm⟩).map (algebraMap B A)
  · intro x
    have hx : IsIntegral B (algebraMap A F x) :=
      IsIntegralClosure.isIntegral_iff.mpr ⟨x, rfl⟩
    obtain ⟨m, hm⟩ := hx.exists_multiple_integral_of_isLocalization M (algebraMap A F x)
    obtain ⟨c, hc⟩ := (IsIntegralClosure.isIntegral_iff (A := C)).mp hm
    refine ⟨⟨c, ⟨algebraMap R C m, m, m.property, rfl⟩⟩, ?_⟩
    apply IsIntegralClosure.algebraMap_injective A B F
    simp only [map_mul, ← IsScalarTower.algebraMap_apply, hc, Submonoid.smul_def,
      Algebra.smul_def]
    exact mul_comm _ _
  · intro x y h
    have hxy : x = y := IsIntegralClosure.algebraMap_injective C R F (by
      simpa only [IsScalarTower.algebraMap_apply C A F] using congrArg (algebraMap A F) h)
    exact ⟨1, by simpa using hxy⟩

end Ladic
