/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.WittAlgebraLift
import Suzuki.WittPhase
import Mathlib.RingTheory.WittVector.Compare

/-! Faithful translations of the Witt covering algebra by the constant
length-two Witt group over F₂. This constructs deck automorphisms; it does
not assume that they exhaust all automorphisms over a disconnected base
ring.
-/

namespace Suzuki

variable {A : Type*} [CommRing A] [Nontrivial A] [CharP A 2]

noncomputable def wittConstant : W₂ (ZMod 2) →+ W₂ A :=
  W₂.map (ZMod.castHom (dvd_refl 2) A)

omit [Nontrivial A] in
theorem wittConstant_injective : Function.Injective (wittConstant (A := A)) := by
  intro x y hh
  apply W₂.ext
  · exact ZMod.castHom_injective A (congrArg (fun w : W₂ A => w.coeff 0) hh)
  · exact ZMod.castHom_injective A (congrArg (fun w : W₂ A => w.coeff 1) hh)

omit [Nontrivial A] in
theorem wittConstant_AS (b : W₂ (ZMod 2)) : W₂.artinSchreier (wittConstant (A := A) b) = 0 := by
  rw [wittConstant, ← W₂.map_artinSchreier, W₂.artinSchreier_zmod_two, map_zero]

omit [Nontrivial A] in
theorem wittConstant_natural {B : Type*} [CommRing B] [CharP B 2] (g : A →+* B) (b : W₂ (ZMod 2)) :
    W₂.map g (wittConstant (A := A) b) = wittConstant (A := B) b := by
  rw [wittConstant, W₂.map_comp]
  have hh : g.comp (ZMod.castHom (dvd_refl 2) A) = ZMod.castHom (dvd_refl 2) B := RingHom.ext_zmod _ _
  rw [hh]
  rfl

noncomputable def wittDeckMap (f : W₂ A) (b : W₂ (ZMod 2)) : WittAlgebra f →ₐ[A] WittAlgebra f :=
  wittLift f (wittUniversal f + W₂.map (algebraMap A (WittAlgebra f)) (wittConstant b)) (by
    rw [map_add, wittUniversal_equation, ← W₂.map_artinSchreier, wittConstant_AS, map_zero, add_zero])

theorem wittDeckMap_universal (f : W₂ A) (b : W₂ (ZMod 2)) :
    W₂.map (wittDeckMap f b).toRingHom (wittUniversal f) =
      wittUniversal f + W₂.map (algebraMap A (WittAlgebra f)) (wittConstant b) :=
  wittLift_universal _ _ _

theorem wittDeckMap_zero (f : W₂ A) : wittDeckMap f 0 = AlgHom.id A (WittAlgebra f) := by
  apply wittAlgebra_hom_ext_universal f
  rw [wittDeckMap_universal, map_zero, map_zero, add_zero]
  rfl

theorem wittDeckMap_add (f : W₂ A) (b d : W₂ (ZMod 2)) :
    (wittDeckMap f b).comp (wittDeckMap f d) = wittDeckMap f (b + d) := by
  apply wittAlgebra_hom_ext_universal f
  change W₂.map ((wittDeckMap f b).toRingHom.comp (wittDeckMap f d).toRingHom) _ = _
  rw [← W₂.map_comp, wittDeckMap_universal, map_add, wittDeckMap_universal,
    W₂.map_algebraMap, wittDeckMap_universal, map_add, map_add, add_assoc]

noncomputable def wittDeckEquiv (f : W₂ A) (b : W₂ (ZMod 2)) : WittAlgebra f ≃ₐ[A] WittAlgebra f :=
  AlgEquiv.ofAlgHom (wittDeckMap f b) (wittDeckMap f (-b))
    (by rw [wittDeckMap_add, add_neg_cancel, wittDeckMap_zero])
    (by rw [wittDeckMap_add, neg_add_cancel, wittDeckMap_zero])

theorem wittDeckEquiv_universal (f : W₂ A) (b : W₂ (ZMod 2)) :
    W₂.map (wittDeckEquiv f b).toRingHom (wittUniversal f) =
      wittUniversal f + W₂.map (algebraMap A (WittAlgebra f)) (wittConstant b) :=
  wittDeckMap_universal f b

noncomputable def wittDeckAction (f : W₂ A) :
    Multiplicative (W₂ (ZMod 2)) →* (WittAlgebra f ≃ₐ[A] WittAlgebra f) where
  toFun b := wittDeckEquiv f b.toAdd
  map_one' := by
    apply AlgEquiv.coe_toAlgHom_injective
    exact wittDeckMap_zero f
  map_mul' b d := by
    apply AlgEquiv.coe_toAlgHom_injective
    exact (wittDeckMap_add f b.toAdd d.toAdd).symm

theorem wittDeckAction_injective (f : W₂ A) : Function.Injective (wittDeckAction f) := by
  intro b d hh
  have hw := congrArg (fun e : WittAlgebra f ≃ₐ[A] WittAlgebra f =>
    W₂.map e.toRingHom (wittUniversal f)) hh
  change W₂.map (wittDeckEquiv f b.toAdd).toRingHom (wittUniversal f) =
    W₂.map (wittDeckEquiv f d.toAdd).toRingHom (wittUniversal f) at hw
  rw [wittDeckEquiv_universal, wittDeckEquiv_universal] at hw
  have he := add_left_cancel hw
  have hc : wittConstant (A := A) b.toAdd = wittConstant d.toAdd := by
    apply W₂.ext
    · exact wittAlgebra_base_injective f (congrArg (fun w : W₂ (WittAlgebra f) => w.coeff 0) he)
    · exact wittAlgebra_base_injective f (congrArg (fun w : W₂ (WittAlgebra f) => w.coeff 1) he)
  exact wittConstant_injective hc

theorem wittDeckGroup_card : Fintype.card (Multiplicative (W₂ (ZMod 2))) = 4 := by
  change Fintype.card (W₂ (ZMod 2)) = 4
  rw [TruncatedWittVector.card, ZMod.card]
  decide

noncomputable def wittCyclicGroupEquiv :
    Multiplicative (ZMod 4) ≃* Multiplicative (W₂ (ZMod 2)) :=
  (TruncatedWittVector.zmodEquivTrunc 2 2).toAddEquiv.toMultiplicative

noncomputable def wittCyclicAction (f : W₂ A) :
    Multiplicative (ZMod 4) →* (WittAlgebra f ≃ₐ[A] WittAlgebra f) :=
  (wittDeckAction f).comp wittCyclicGroupEquiv.toMonoidHom

theorem wittCyclicAction_injective (f : W₂ A) : Function.Injective (wittCyclicAction f) :=
  (wittDeckAction_injective f).comp wittCyclicGroupEquiv.injective

end Suzuki
