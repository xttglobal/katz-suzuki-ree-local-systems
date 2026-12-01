/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AdditiveTorsionTower

/-! Coordinate proofs for torsion inverse limits, kept over abstract
abelian groups so geometric coefficient records never enter their proofs. -/

@[expose] public noncomputable section
universe u v w
namespace Ladic

theorem torsionCoordinate_transition
    {A : Type u} {A' : Type v} {B : Type w}
    [AddCommGroup A] [AddCommGroup A'] [AddCommGroup B]
    (ℓ r : ℕ) (d : A' →+ A) (f : A →+ B) (f' : A' →+ B)
    (e : A ≃+ additiveTorsionSubgroup B (ℓ ^ r))
    (e' : A' ≃+ additiveTorsionSubgroup B (ℓ ^ (r + 1)))
    (he : ∀ x, (e x).val = f x) (he' : ∀ x, (e' x).val = f' x)
    (ht : ∀ x, f (d x) = ℓ • f' x) (x : A') :
    e (d x) = additiveTorsionTransition B ℓ r (e' x) := by
  apply Subtype.ext
  exact (he (d x)).trans ((ht x).trans (congrArg (fun y : B => ℓ • y) (he' x)).symm)

def torsionCoordinateLimitEquiv
    {A : ℕ → Type u} {B : Type v}
    [∀ r, AddCommGroup (A r)] [AddCommGroup B]
    (ℓ : ℕ) (d : ∀ r, A (r + 1) →+ A r) (f : ∀ r, A r →+ B)
    (e : ∀ r, A r ≃+ additiveTorsionSubgroup B (ℓ ^ r))
    (he : ∀ r x, (e r x).val = f r x)
    (ht : ∀ r x, f r (d r x) = ℓ • f (r + 1) x) :
    compatibleSequenceSubgroup A d ≃+ additiveTorsionTate B ℓ :=
  compatibleSequenceEquiv d (additiveTorsionTransition B ℓ) e
    (fun r => torsionCoordinate_transition ℓ r (d r) (f r) (f (r + 1))
      (e r) (e (r + 1)) (he r) (he (r + 1)) (ht r))

theorem torsionCoordinateLimitEquiv_coordinate
    {A : ℕ → Type u} {B : Type v}
    [∀ r, AddCommGroup (A r)] [AddCommGroup B]
    (ℓ : ℕ) (d : ∀ r, A (r + 1) →+ A r) (f : ∀ r, A r →+ B)
    (e : ∀ r, A r ≃+ additiveTorsionSubgroup B (ℓ ^ r))
    (he : ∀ r x, (e r x).val = f r x)
    (ht : ∀ r x, f r (d r x) = ℓ • f (r + 1) x)
    (x : compatibleSequenceSubgroup A d) (r : ℕ) :
    ((torsionCoordinateLimitEquiv ℓ d f e he ht x).val r).val = f r (x.val r) :=
  he r (x.val r)

end Ladic
