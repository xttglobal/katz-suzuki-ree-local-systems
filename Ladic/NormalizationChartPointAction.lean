/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NormalizationGlobalFiber
public import Mathlib.RingTheory.Ideal.Pointwise

/-! Evaluation of an equivariant normalization chart at acted-on prime
ideals and at a field-valued point's kernel. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
open scoped Pointwise
universe u

theorem specInverseAction_point_eq_smul {G B : Type u} [Group G] [CommRing B]
    [MulSemiringAction G B] (g : G) (P : PrimeSpectrum B) :
    Spec.map (CommRingCat.ofHom (MulSemiringAction.toRingHom G B g⁻¹)) P =
      (⟨g • P.asIdeal, Ideal.IsPrime.smul g⟩ : PrimeSpectrum B) := by
  apply PrimeSpectrum.ext
  change P.asIdeal.comap (MulSemiringAction.toRingHom G B g⁻¹) = g • P.asIdeal
  exact P.asIdeal.pointwise_smul_eq_comap.symm

theorem normalizationChart_smul_point {G B : Type u} [Group G] [CommRing B]
    [MulSemiringAction G B] {X : Scheme.{u}} (i : Spec (.of B) ⟶ X)
    (g : G) (a : X ⟶ X)
    (h : Spec.map (CommRingCat.ofHom (MulSemiringAction.toRingHom G B g⁻¹)) ≫ i = i ≫ a)
    (P : PrimeSpectrum B) :
    i (⟨g • P.asIdeal, Ideal.IsPrime.smul g⟩ : PrimeSpectrum B) = a (i P) := by
  have he := congrArg (fun f : Spec (.of B) ⟶ X => f P) h
  simpa only [Scheme.Hom.comp_apply, specInverseAction_point_eq_smul] using he

theorem normalizationChart_kernelPoint_value {B K : Type u} [CommRing B] [Field K]
    {X : Scheme.{u}} (i : Spec (.of B) ⟶ X) (φ : B →+* K)
    (a : Spec (.of K) ⟶ X) (h : Spec.map (CommRingCat.ofHom φ) ≫ i = a) :
    i (⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩ : PrimeSpectrum B) =
      a (IsLocalRing.closedPoint K) := by
  have he := congrArg (fun f : Spec (.of K) ⟶ X => f (IsLocalRing.closedPoint K)) h
  simpa only [Scheme.Hom.comp_apply, spec_fieldPoint_eq_ker] using he

end Ladic
