/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.RingHom.Finite

/-! Integral closure is invariant under a commuting change of both
affine coordinates. This is used for the canonical Gamma-Spec
coordinates of relative normalization, not to change the equation field. -/
noncomputable section
namespace Ladic
set_option autoImplicit false
universe u
variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra S B]

def integralClosureCoordinateEquiv (eR : R ≃+* S) (eA : A ≃+* B)
    (h : (algebraMap S B).comp eR.toRingHom = eA.toRingHom.comp (algebraMap R A)) :
    integralClosure R A ≃+* integralClosure S B := by
  have hi : (algebraMap R A).comp eR.symm.toRingHom =
      eA.symm.toRingHom.comp (algebraMap S B) := by
    ext s
    apply eA.injective
    have hs := congrArg (fun f : R →+* B => f (eR.symm s)) h
    change (algebraMap S B) (eR (eR.symm s)) = eA ((algebraMap R A) (eR.symm s)) at hs
    rw [eR.apply_symm_apply] at hs
    change eA ((algebraMap R A) (eR.symm s)) = eA (eA.symm ((algebraMap S B) s))
    rw [eA.apply_symm_apply]
    exact hs.symm
  exact
    { toFun := fun x => ⟨eA x.val, x.property.map_of_comp_eq eR.toRingHom eA.toRingHom h⟩
      invFun := fun x => ⟨eA.symm x.val,
        x.property.map_of_comp_eq eR.symm.toRingHom eA.symm.toRingHom hi⟩
      left_inv := fun x => Subtype.ext (eA.symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext (eA.apply_symm_apply x.val)
      map_mul' := fun x y => Subtype.ext (map_mul eA x.val y.val)
      map_add' := fun x y => Subtype.ext (map_add eA x.val y.val) }

theorem integralClosureCoordinateEquiv_finite (eR : R ≃+* S) (eA : A ≃+* B)
    (h : (algebraMap S B).comp eR.toRingHom = eA.toRingHom.comp (algebraMap R A))
    [Module.Finite R (integralClosure R A)] :
    (algebraMap S (integralClosure S B)).Finite := by
  let e := integralClosureCoordinateEquiv eR eA h
  have he : algebraMap S (integralClosure S B) =
      e.toRingHom.comp ((algebraMap R (integralClosure R A)).comp eR.symm.toRingHom) := by
    ext s
    have hs := congrArg (fun f : R →+* B => f (eR.symm s)) h
    change (algebraMap S B) (eR (eR.symm s)) = eA ((algebraMap R A) (eR.symm s)) at hs
    rw [eR.apply_symm_apply] at hs
    exact hs
  rw [he]
  exact (RingHom.Finite.of_surjective e.toRingHom e.surjective).comp
    ((RingHom.finite_algebraMap.mpr inferInstance).comp
      (RingHom.Finite.of_surjective eR.symm.toRingHom eR.symm.surjective))

end Ladic
