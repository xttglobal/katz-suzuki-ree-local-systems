/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.GroupWithZero.Associated

/-! A coordinate scaling extends to its principal localization and restricts
to any subring carried onto itself. -/
noncomputable section
namespace Ree.ProperSemilinear
open Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section
variable {A O : Type*} [CommRing A] [CommRing O] [Algebra A O]
  (x : A) [IsLocalization.Away x O] (a : A ≃+* A) (hx : Associated x (a x))
def awayEquiv : O ≃+* O := by
  letI : IsLocalization.Away (a x) O := IsLocalization.Away.of_associated hx
  exact IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers x) (T := Submonoid.powers (a x))
    O O a (Submonoid.map_powers _ _)

theorem awayEquiv_algebraMap (t : A) :
    awayEquiv (O := O) x a hx (algebraMap A O t) = algebraMap A O (a t) := by
  letI : IsLocalization.Away (a x) O := IsLocalization.Away.of_associated hx
  exact IsLocalization.ringEquivOfRingEquiv_eq (M := Submonoid.powers x) (T := Submonoid.powers (a x))
    (Submonoid.map_powers _ _) t
end

section
variable {A O : Type*} [CommRing A] [CommRing O] (i : A →+* O)
  (hi : Function.Injective i) (o : O ≃+* O)
  (forward : ∀ x, o (i x) ∈ i.range) (inverse : ∀ x, o.symm (i x) ∈ i.range)

def restrictRange : A ≃+* A := by
  let e := RingEquiv.ofBijective i.rangeRestrict ⟨fun x y h => hi (congrArg Subtype.val h),i.rangeRestrict_surjective⟩
  let r : i.range ≃+* i.range :=
    { toFun := fun x => ⟨o x.val, by obtain ⟨t,ht⟩ := x.property; exact ht ▸ forward t⟩
      invFun := fun x => ⟨o.symm x.val, by obtain ⟨t,ht⟩ := x.property; exact ht ▸ inverse t⟩
      left_inv := fun _ => Subtype.ext (o.symm_apply_apply _)
      right_inv := fun _ => Subtype.ext (o.apply_symm_apply _)
      map_mul' := fun _ _ => Subtype.ext (map_mul o _ _)
      map_add' := fun _ _ => Subtype.ext (map_add o _ _) }
  exact e.trans (r.trans e.symm)

theorem restrictRange_apply (x : A) :
    i (restrictRange i hi o forward inverse x) = o (i x) := by
  let e := RingEquiv.ofBijective i.rangeRestrict ⟨fun x y h => hi (congrArg Subtype.val h),i.rangeRestrict_surjective⟩
  let y : i.range := ⟨o (i x), forward x⟩
  exact congrArg Subtype.val (e.apply_symm_apply y)
end

section
variable {k R : Type*} [CommRing k] [CommRing R] (f : k[X][X]) (i : AdjoinRoot f →+* R)
  (T : Subring R)
theorem adjoinRoot_image_mem
    (base : ∀ c : k, i (AdjoinRoot.of f (C c)) ∈ T)
    (x : i (AdjoinRoot.of f X) ∈ T) (y : i (AdjoinRoot.root f) ∈ T)
    (t : AdjoinRoot f) : i t ∈ T := by
  have coeff (p : k[X]) : i (AdjoinRoot.of f p) ∈ T := by
    induction p using Polynomial.induction_on' with
    | add _ _ ha hb => simpa only [map_add] using T.add_mem ha hb
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow]
      exact T.mul_mem (base c) (T.pow_mem x _)
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective t
  induction p using Polynomial.induction_on' with
  | add _ _ ha hb => simpa only [map_add] using T.add_mem ha hb
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow]
    exact T.mul_mem (coeff c) (T.pow_mem y _)
end
end Ree.ProperSemilinear
