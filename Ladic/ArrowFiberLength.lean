/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.Algebra.Category.Ring.Basic

/-! Fiber quotient length is invariant under an isomorphism of local
ring maps. The invariant uses the target map and maximal ideal. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory
universe u

def ringMapFiberLength {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing A]
    (f : A →+* B) : ℕ∞ :=
  Module.length B (B ⧸ (IsLocalRing.maximalIdeal A).map f)

theorem ringMapFiberLength_equiv {A B A' B' : Type u}
    [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
    [IsLocalRing A] [IsLocalRing A']
    (f : A →+* B) (f' : A' →+* B') (a : A ≃+* A') (b : B ≃+* B')
    (h : b.toRingHom.comp f = f'.comp a.toRingHom) :
    ringMapFiberLength f = ringMapFiberLength f' := by
  letI : Algebra B B' := b.toRingHom.toAlgebra
  let e : B ≃ₐ[B] B' := AlgEquiv.ofBijective (Algebra.ofId B B') b.bijective
  have hi : (IsLocalRing.maximalIdeal A').map f' =
      ((IsLocalRing.maximalIdeal A).map f).map e.toRingHom := by
    rw [Ideal.map_map]
    change (IsLocalRing.maximalIdeal A').map f' =
      (IsLocalRing.maximalIdeal A).map (b.toRingHom.comp f)
    rw [h, ← Ideal.map_map]
    exact congrArg (fun J : Ideal A' => J.map f')
      (IsLocalRing.map_ringEquiv_maximalIdeal a).symm
  let q := Ideal.quotientEquivAlg ((IsLocalRing.maximalIdeal A).map f)
    ((IsLocalRing.maximalIdeal A').map f') e hi
  exact q.toLinearEquiv.length_eq.trans (Module.length_eq_of_surjective b.surjective)

theorem arrowFiberLength_eq {A B A' B' : CommRingCat.{u}}
    [IsLocalRing A] [IsLocalRing A'] {f : A ⟶ B} {f' : A' ⟶ B'}
    (e : Arrow.mk f ≅ Arrow.mk f') :
    ringMapFiberLength f.hom = ringMapFiberLength f'.hom := by
  let a : A ≃+* A' := (Arrow.leftFunc.mapIso e).commRingCatIsoToRingEquiv
  let b : B ≃+* B' := (Arrow.rightFunc.mapIso e).commRingCatIsoToRingEquiv
  exact ringMapFiberLength_equiv f.hom f'.hom a b
    (CommRingCat.hom_ext_iff.mp e.hom.w.symm)

end Ladic
