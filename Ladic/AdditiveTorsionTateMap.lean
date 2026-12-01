/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AdditiveTorsionTower

/-! Additive maps act on compatible sequences and torsion Tate groups. -/

@[expose] public noncomputable section
universe u v
namespace Ladic

def compatibleSequenceMap {A : ℕ → Type u} {B : ℕ → Type v}
    [∀ r, AddCommGroup (A r)] [∀ r, AddCommGroup (B r)]
    (d : ∀ r, A (r + 1) →+ A r) (t : ∀ r, B (r + 1) →+ B r)
    (f : ∀ r, A r →+ B r)
    (hf : ∀ r x, t r (f (r + 1) x) = f r (d r x)) :
    compatibleSequenceSubgroup A d →+ compatibleSequenceSubgroup B t where
  toFun x := ⟨fun r => f r (x.val r), fun r =>
    (hf r (x.val (r + 1))).trans (congrArg (f r) (x.property r))⟩
  map_zero' := Subtype.ext (funext fun r => (f r).map_zero)
  map_add' x y := Subtype.ext (funext fun r => (f r).map_add (x.val r) (y.val r))

def additiveTorsionMap {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (n : ℕ) : additiveTorsionSubgroup A n →+ additiveTorsionSubgroup B n where
  toFun x := ⟨f x.val, by
    change n • f x.val = 0
    exact (map_nsmul f n x.val).symm.trans
      ((congrArg f x.property).trans f.map_zero)⟩
  map_zero' := Subtype.ext f.map_zero
  map_add' x y := Subtype.ext (f.map_add x.val y.val)

def additiveTorsionTateMap {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (ℓ : ℕ) : additiveTorsionTate A ℓ →+ additiveTorsionTate B ℓ := by
  change compatibleSequenceSubgroup (fun r => additiveTorsionSubgroup A (ℓ ^ r))
      (additiveTorsionTransition A ℓ) →+
    compatibleSequenceSubgroup (fun r => additiveTorsionSubgroup B (ℓ ^ r))
      (additiveTorsionTransition B ℓ)
  exact compatibleSequenceMap
    (A := fun r => additiveTorsionSubgroup A (ℓ ^ r))
    (B := fun r => additiveTorsionSubgroup B (ℓ ^ r)) (additiveTorsionTransition A ℓ) (additiveTorsionTransition B ℓ)
    (fun r => additiveTorsionMap f (ℓ ^ r))
    (fun _ x => Subtype.ext (map_nsmul f ℓ x.val).symm)

theorem additiveTorsionTateMap_coordinate {A : Type u} {B : Type v}
    [AddCommGroup A] [AddCommGroup B] (f : A →+ B) (ℓ : ℕ)
    (x : additiveTorsionTate A ℓ) (r : ℕ) :
    ((additiveTorsionTateMap f ℓ x).val r).val = f (x.val r).val := rfl

end Ladic
