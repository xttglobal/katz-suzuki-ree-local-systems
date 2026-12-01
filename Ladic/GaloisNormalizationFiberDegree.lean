/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NormalizationGlobalFiber
public import Mathlib.NumberTheory.RamificationInertia.Galois

/-! Original finite flat invariant normalization fiber degrees, transported
to scheme fibers. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u

theorem galoisPrimeFiber_card_mul_index {A B G : Type u}
    [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]
    [Module.Finite A B] [Module.Flat A B] [Group G] [Finite G]
    [MulSemiringAction G B] [IsGaloisGroup G A B]
    (p : Ideal A) [p.IsPrime] (P : Ideal B) [P.IsPrime] [P.LiesOver p]
    (hres : P.inertiaDeg A = 1) :
    Nat.card (p.primesOver B) * P.ramificationIdx A = Nat.card G := by
  have h := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p B G
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx p P G,
    Ideal.inertiaDegIn_eq_inertiaDeg p P G, hres, mul_one] at h
  exact h

theorem normalizationChart_fiber_card_mul_index {A B G : Type u}
    [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]
    [Module.Finite A B] [Module.Flat A B] [Group G] [Finite G]
    [MulSemiringAction G B] [IsGaloisGroup G A B]
    {X Y : Scheme.{u}} (f : X ⟶ Y) (j : Spec (.of A) ⟶ Y) [IsOpenImmersion j]
    (k : Spec (.of B) ⟶ X) [IsOpenImmersion k]
    (hs : k ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ j)
    (hr : ∀ x : X, (∃ q, k q = x) ↔ ∃ v, j v = f x)
    (P : PrimeSpectrum B) (hres : P.asIdeal.inertiaDeg A = 1) :
    Nat.card {x : X // f x = f (k P)} * P.asIdeal.ramificationIdx A = Nat.card G := by
  let p := PrimeSpectrum.comap (algebraMap A B) P
  letI : P.asIdeal.LiesOver p.asIdeal := Ideal.over_under _
  have hb : j p = f (k P) :=
    (congrArg (fun t : Spec (.of B) ⟶ Y => t P) hs).symm
  let E := (normalizationFiberEquiv f j k hs hr p).trans
    (Equiv.subtypeEquivRight (fun x => by rw [hb]))
  have h := galoisPrimeFiber_card_mul_index (G := G) p.asIdeal P.asIdeal hres
  rw [Nat.card_congr E] at h
  exact h

end Ladic
