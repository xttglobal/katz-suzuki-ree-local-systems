/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.AdicCompletion.Algebra

/-! Passage from compatible ring isomorphisms of all finite levels to an
isomorphism of the adic completions. -/
noncomputable section
namespace Katz.GaussChartSpecialization
open AdicCompletion
set_option backward.isDefEq.respectTransparency false

private theorem eval_compatible {R : Type*} [CommRing R] (I : Ideal R) {m n : ℕ} (h : m ≤ n)
    (x : AdicCompletion I R) :
    Ideal.Quotient.factorPow I h (evalₐ I n x) = evalₐ I m x := by
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (x.val n)
  have rn := factor_eval_eq_evalₐ I (n := n) x (by simp)
  have rm := factor_eval_eq_evalₐ I (n := m) x (by simp)
  change Ideal.Quotient.factor (show I^n • ⊤ ≤ I^n by simp) (x.val n) = _ at rn
  change Ideal.Quotient.factor (show I^m • ⊤ ≤ I^m by simp) (x.val m) = _ at rm
  rw [← rn, ← rm, ← x.property h, ← hb]
  rfl

def liftLevels {R S : Type*} [CommRing R] [CommRing S] (I : Ideal R) (J : Ideal S)
    (f : ∀ n : ℕ, R ⧸ I^n →+* S ⧸ J^n)
    (hf : ∀ {m n} (h : m ≤ n) (x : R ⧸ I^n), Ideal.Quotient.factorPow J h (f n x) =
      f m (Ideal.Quotient.factorPow I h x)) :
    AdicCompletion I R →+* AdicCompletion J S :=
  liftRingHom J (fun n => (f n).comp (evalₐ I n).toRingHom) fun {m n} h => by
    ext x
    change Ideal.Quotient.factorPow J h (f n (evalₐ I n x)) = f m (evalₐ I m x)
    rw [hf, eval_compatible]

theorem eval_liftLevels {R S : Type*} [CommRing R] [CommRing S] (I : Ideal R) (J : Ideal S)
    (f : ∀ n : ℕ, R ⧸ I^n →+* S ⧸ J^n)
    (hf : ∀ {m n} (h : m ≤ n) (x : R ⧸ I^n), Ideal.Quotient.factorPow J h (f n x) =
      f m (Ideal.Quotient.factorPow I h x)) (n : ℕ) (x : AdicCompletion I R) :
    evalₐ J n (liftLevels I J f hf x) = f n (evalₐ I n x) := by
  unfold liftLevels
  apply evalₐ_liftRingHom J _ (fun {m k} h => ?_) n x
  apply RingHom.ext
  intro y
  change Ideal.Quotient.factorPow J h (f k (evalₐ I k y)) = f m (evalₐ I m y)
  rw [hf, eval_compatible]

def adicEquivOfLevels {R S : Type*} [CommRing R] [CommRing S] (I : Ideal R) (J : Ideal S)
    (e : ∀ n : ℕ, R ⧸ I^n ≃+* S ⧸ J^n)
    (natural : ∀ {m n} (h : m ≤ n) (x : R ⧸ I^n), Ideal.Quotient.factorPow J h (e n x) =
      e m (Ideal.Quotient.factorPow I h x)) :
    AdicCompletion I R ≃+* AdicCompletion J S := by
  let f := liftLevels I J (fun n => (e n).toRingHom) natural
  have inv {m n} (h : m ≤ n) (y : S ⧸ J^n) :
      Ideal.Quotient.factorPow I h ((e n).symm y) = (e m).symm (Ideal.Quotient.factorPow J h y) := by
    apply (e m).injective
    rw [← natural, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  let g := liftLevels J I (fun n => (e n).symm.toRingHom) inv
  exact RingEquiv.ofRingHom f g (by
    apply RingHom.ext
    intro x
    apply ext_evalₐ
    intro n
    change evalₐ J n (f (g x)) = _
    rw [show evalₐ J n (f (g x)) = (e n) (evalₐ I n (g x)) from
      eval_liftLevels I J _ natural n (g x), show evalₐ I n (g x) = (e n).symm (evalₐ J n x) from
      eval_liftLevels J I _ inv n x, RingEquiv.apply_symm_apply]
    rfl) (by
    apply RingHom.ext
    intro x
    apply ext_evalₐ
    intro n
    change evalₐ I n (g (f x)) = _
    rw [show evalₐ I n (g (f x)) = (e n).symm (evalₐ J n (f x)) from
      eval_liftLevels J I _ inv n (f x), show evalₐ J n (f x) = (e n) (evalₐ I n x) from
      eval_liftLevels I J _ natural n x, RingEquiv.symm_apply_apply]
    rfl)

theorem adicEquivOfLevels_eval {R S : Type*} [CommRing R] [CommRing S] (I : Ideal R) (J : Ideal S)
    (e : ∀ n : ℕ, R ⧸ I^n ≃+* S ⧸ J^n)
    (natural : ∀ {m n} (h : m ≤ n) (x : R ⧸ I^n), Ideal.Quotient.factorPow J h (e n x) =
      e m (Ideal.Quotient.factorPow I h x)) (n : ℕ) (x : AdicCompletion I R) :
    evalₐ J n (adicEquivOfLevels I J e natural x) = e n (evalₐ I n x) :=
  eval_liftLevels I J (fun m => (e m).toRingHom) natural n x

end Katz.GaussChartSpecialization
