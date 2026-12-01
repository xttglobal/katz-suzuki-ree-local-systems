/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Group.Subgroup.Ker

/-! The units of the square-zero coefficient thickening reducing to identity
form the original additive module of infinitesimal sections. The equivalence
is the unit 1 + epsilon r, with inverse 1 - epsilon r. -/
noncomputable section
namespace Ladic
variable (R : Type*) [CommRing R]

def dualNumberRingMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    DualNumber R →+* DualNumber S where
  toFun x := ⟨f x.fst, f x.snd⟩
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_mul' x y := by apply TrivSqZeroExt.ext <;> simp [DualNumber.snd_mul]
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_add' x y := by apply TrivSqZeroExt.ext <;> simp

def dualNumberInfinitesimalUnit (r : R) : (DualNumber R)ˣ where
  val := ⟨1, r⟩
  inv := ⟨1, -r⟩
  val_inv := by
    apply TrivSqZeroExt.ext <;> simp [DualNumber.snd_mul]
  inv_val := by
    apply TrivSqZeroExt.ext <;> simp [DualNumber.snd_mul]

def dualNumberUnitReduction : (DualNumber R)ˣ →* Rˣ :=
  Units.map (TrivSqZeroExt.fstHom R R R).toRingHom.toMonoidHom

def dualNumberInfinitesimalUnitKernelEquiv :
    Multiplicative R ≃* (dualNumberUnitReduction R).ker where
  toFun r := ⟨dualNumberInfinitesimalUnit R r.toAdd, by
    apply Units.ext
    rfl⟩
  invFun u := Multiplicative.ofAdd u.val.val.snd
  left_inv _ := rfl
  right_inv u := by
    apply Subtype.ext
    apply Units.ext
    apply TrivSqZeroExt.ext
    · have h := congrArg (fun v : Rˣ => v.val) u.property
      exact h.symm
    · rfl
  map_mul' r s := by
    apply Subtype.ext
    apply Units.ext
    apply TrivSqZeroExt.ext
    · simp [dualNumberInfinitesimalUnit]
    · change r.toAdd + s.toAdd = 1 * s.toAdd + r.toAdd * 1
      simpa only [one_mul, mul_one] using add_comm r.toAdd s.toAdd

theorem dualNumberInfinitesimalUnitKernelEquiv_apply (r : R) :
    (dualNumberInfinitesimalUnitKernelEquiv R (Multiplicative.ofAdd r)).val.val =
      (⟨1, r⟩ : DualNumber R) := rfl

theorem dualNumberInfinitesimalUnit_naturality
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (r : R) :
    Units.map (dualNumberRingMap f).toMonoidHom (dualNumberInfinitesimalUnit R r) =
      dualNumberInfinitesimalUnit S (f r) := by
  apply Units.ext
  apply TrivSqZeroExt.ext
  · exact f.map_one
  · rfl

theorem dualNumberInfinitesimalUnit_antiNorm_iff
    (f : R →+* R) (r : R) :
    Units.map (dualNumberRingMap f).toMonoidHom (dualNumberInfinitesimalUnit R r) *
      dualNumberInfinitesimalUnit R r = 1 ↔ f r = -r := by
  rw [dualNumberInfinitesimalUnit_naturality]
  constructor
  · intro h
    have hs := congrArg (fun u : (DualNumber R)ˣ => u.val.snd) h
    change 1 * r + f r * 1 = 0 at hs
    simp only [one_mul, mul_one] at hs
    exact add_eq_zero_iff_eq_neg.mp (by simpa only [add_comm] using hs)
  · intro h
    apply Units.ext
    apply TrivSqZeroExt.ext
    · simp [dualNumberInfinitesimalUnit]
    · change 1 * r + f r * 1 = 0
      simp only [one_mul, mul_one, h, add_neg_cancel]

end Ladic
