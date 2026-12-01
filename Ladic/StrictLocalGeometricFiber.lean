/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IntegralIdempotentDescent
public import Ladic.WeaklyEtaleNormalClosure
public import Ladic.StrictHenselianIntegralExtension
public import Ladic.IntegralLocalTensor
public import Ladic.WeaklyEtaleFieldAlgebra
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

@[expose] public section
open scoped TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (A B K : Type u) [CommRing A] [CommRing B] [Field K]
  [StrictHenselianLocalRing A] [IsLocalRing B]
  [Algebra A B] [Algebra A K] [Algebra.WeaklyEtale A B]
  [IsLocalHom (algebraMap A B)]

/-- Every field-valued fiber of a local weakly étale map from a strictly
henselian ring has only trivial idempotents. -/
theorem strictLocal_fieldTensor_idempotent (e : K ⊗[A] B)
    (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  let R := integralClosure A K
  haveI : StrictHenselianLocalRing R := strictHenselian_integral_domain_extension A R
  haveI : IsLocalHom (algebraMap A R) := integral_domain_local_map A R
  have hres := strictHenselian_integral_residue_purelyInseparable A R
  haveI : IsLocalRing (B ⊗[A] R) := integral_tensor_isLocalRing A B R (Or.inr hres)
  let C := R ⊗[A] B
  haveI : IsLocalRing C := (Algebra.TensorProduct.comm A B R).toRingEquiv.isLocalRing
  haveI : IsIntegrallyClosedIn C (C ⊗[R] K) :=
    weaklyEtale_fieldTensor_integrallyClosed R C K
  let E : (C ⊗[R] K) ≃ₐ[R] K ⊗[A] B :=
    (Algebra.TensorProduct.comm R C K).trans
      (Algebra.TensorProduct.cancelBaseChange A R R K B)
  have he' : IsIdempotentElem (E.symm e) := by
    change E.symm e * E.symm e = E.symm e
    rw [← map_mul, he.eq]
  rcases integrallyClosed_local_idempotent C (C ⊗[R] K) he' with h | h
  · left
    simpa using congrArg E h
  · right
    simpa using congrArg E h

/-- The field-valued fibers are fields. Faithful flatness proves their
nontriviality, so no fiber-existence assumption is added. -/
theorem strictLocal_fieldTensor_isField : IsField (K ⊗[A] B) := by
  haveI : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact isField_of_pure_ideals_of_trivial_idempotents (K ⊗[A] B)
    (weaklyEtaleFieldAlgebra_pure K _) (strictLocal_fieldTensor_idempotent A B K)

/-- After any separably closed field-valued base change, the local weakly
étale map is an isomorphism. This is the geometric-fiber step in Olivier. -/
theorem strictLocal_sepClosed_fieldTensor_bijective [IsSepClosed K] :
    Function.Bijective (algebraMap K (K ⊗[A] B)) := by
  letI := (strictLocal_fieldTensor_isField A B K).toField
  exact sepClosed_weaklyEtaleField_bijective K (K ⊗[A] B)

end Ladic
