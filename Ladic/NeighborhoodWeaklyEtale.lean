/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.WeaklyEtaleCancellation
public import Ladic.IndEtaleEvaluationSection
public import Ladic.HenselianNeighborhoodPair

@[expose] public section
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- A pure ideal inside the Jacobson radical vanishes. -/
theorem pureIdeal_eq_bot_of_le_jacobson {T : Type u} [CommRing T]
    (I : Ideal T) [I.Pure] (h : I ≤ Ideal.jacobson (⊥ : Ideal T)) : I = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨y, hy, hxy⟩ := Ideal.exists_eq_mul_of_pure hx
  have hu : IsUnit (1 - y) := by
    apply Ideal.isUnit_of_sub_one_mem_jacobson_bot
    simpa using (Ideal.jacobson (⊥ : Ideal T)).neg_mem (h hy)
  change x = 0
  apply hu.mul_left_eq_zero.mp
  rw [mul_sub, mul_one, ← hxy, sub_self]

/-- Surjective neighborhood evaluation of a weakly étale algebra is
an isomorphism: its kernel is both pure and Jacobson. -/
theorem indEtale_of_weaklyEtale_evaluation_surjective (R T : Type u)
    [CommRing R] [CommRing T] [Algebra R T] [Algebra.WeaklyEtale R T]
    (hs : Function.Surjective (etaleNeighborhoodEvaluation R T).hom) :
    IsIndEtale R T := by
  let H := etaleNeighborhoodColimit R T
  let ev := (etaleNeighborhoodEvaluation R T).hom
  letI : Algebra H T := ev.toRingHom.toAlgebra
  haveI : IsScalarTower R H T := .of_algebraMap_eq (fun r => (ev.commutes r).symm)
  haveI : Algebra.WeaklyEtale R H :=
    indEtale_weaklyEtale R H (etaleNeighborhoodColimit_isIndEtale R T)
  haveI : Algebra.WeaklyEtale H T := weaklyEtale_of_restrictScalars R H T
  have hf : ev.toRingHom.Flat := (RingHom.flat_algebraMap_iff).mpr
    (inferInstanceAs (Module.Flat H T))
  haveI : (RingHom.ker ev.toRingHom).Pure := pure_kernel_of_flat_surjective ev.toRingHom hf hs
  have hk : RingHom.ker ev.toRingHom = ⊥ :=
    pureIdeal_eq_bot_of_le_jacobson _ (etaleNeighborhoodEvaluation_kernel_le_jacobson R T)
  have hi : Function.Injective ev := (RingHom.injective_iff_ker_eq_bot ev.toRingHom).mpr hk
  exact indEtale_of_algEquiv R (AlgEquiv.ofBijective ev ⟨hi, hs⟩)
    (etaleNeighborhoodColimit_isIndEtale R T)

end Ladic
