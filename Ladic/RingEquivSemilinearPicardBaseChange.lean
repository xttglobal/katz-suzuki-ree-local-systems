/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.PicardGroup
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! Extension of scalars along a ring isomorphism realizes a semilinear
module isomorphism. This is a tensor map and identifies the ring Picard
functor on module representatives. -/
noncomputable section
namespace Ladic
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {R S M N : Type*} [CommRing R] [CommRing S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]

variable (g : R ≃+* S)
local instance : RingHomInvPair g.toRingHom g.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv g
local instance : RingHomInvPair g.symm.toRingHom g.toRingHom :=
  RingHomInvPair.of_ringEquiv g.symm

def ringEquivSemilinearBaseChangeEquiv
    (e : LinearEquiv g.toRingHom (σ' := g.symm.toRingHom) M N) :
    letI := g.toRingHom.toAlgebra
    S ⊗[R] M ≃ₗ[S] N := by
  letI := g.toRingHom.toAlgebra
  letI : Module R N := Module.compHom N g.toRingHom
  letI : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have heR (r : R) (m : M) : e (r • m) = r • (e m : N) := by
    change e (r • m) = g.toRingHom r • e m
    exact e.map_smulₛₗ r m
  let eR : M ≃ₗ[R] N := { e.toAddEquiv with map_smul' := heR }
  let b : S →ₗ[S] M →ₗ[R] N :=
    { toFun s := s • eR.toLinearMap
      map_add' s t := add_smul s t eR.toLinearMap
      map_smul' s t := (smul_smul s t eR.toLinearMap).symm }
  let F : S ⊗[R] M →ₗ[S] N := TensorProduct.AlgebraTensorModule.lift b
  let G : N → S ⊗[R] M := fun x => (1 : S) ⊗ₜ[R] e.symm x
  have hGadd (x y : N) : G (x + y) = G x + G y := by
    exact (congrArg (fun z => (1 : S) ⊗ₜ[R] z) (e.symm.map_add x y)).trans
      (TensorProduct.tmul_add _ _ _)
  have hGF : Function.LeftInverse G F := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp only [G, map_zero, TensorProduct.tmul_zero]
    | tmul s m =>
      change (1 : S) ⊗ₜ[R] e.symm (s • e m) = s ⊗ₜ[R] m
      rw [e.symm.map_smulₛₗ, e.symm_apply_apply, TensorProduct.tmul_smul]
      change (g (g.symm s) * 1) ⊗ₜ[R] m = s ⊗ₜ[R] m
      rw [g.apply_symm_apply, mul_one]
    | add x y hx hy => rw [F.map_add, hGadd, hx, hy]
  have hFG : Function.RightInverse G F := by
    intro x
    change (1 : S) • e (e.symm x) = x
    rw [e.apply_symm_apply, one_smul]
  exact LinearEquiv.ofBijective F ⟨hGF.injective, hFG.surjective⟩

theorem picardMapRingEquiv_semilinear_mk
    [Module.Invertible R M] [Module.Invertible S N]
    (e : LinearEquiv g.toRingHom (σ' := g.symm.toRingHom) M N) :
    CommRing.Pic.mapRingHom g.toRingHom (CommRing.Pic.mk R M) =
      CommRing.Pic.mk S N := by
  letI := g.toRingHom.toAlgebra
  change CommRing.Pic.mk S (S ⊗[R] (CommRing.Pic.mk R M)) = CommRing.Pic.mk S N
  exact CommRing.Pic.mk_eq_mk_iff.mpr
    ⟨(CommRing.Pic.mk.linearEquiv R M).baseChange R S _ _ ≪≫ₗ
      ringEquivSemilinearBaseChangeEquiv g e⟩

end Ladic
