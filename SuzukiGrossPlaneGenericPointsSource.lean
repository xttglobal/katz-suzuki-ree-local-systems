/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlaneTorusBranchSource

/-! The geometric fiber over a point factoring through the generic
point is the set of embeddings of the generic function field. -/
noncomputable section
namespace Suzuki.GrossPlane
open CategoryTheory AlgebraicGeometry Ladic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {Q K Ω : Type} [Field Q] [Field K] [Field Ω] [Algebra Q K] [Algebra Q Ω]
    {T : Scheme} (Y : FiniteEtaleOver T) (η : Spec (.of Q) ⟶ T) (P : Spec (.of K) ⟶ Y.left)
    (D : IsPullback P (Spec.map (CommRingCat.ofHom (algebraMap Q K))) Y.hom η)
    (ξ : Spec (.of Ω) ⟶ T) (hξ : Spec.map (CommRingCat.ofHom (algebraMap Q Ω)) ≫ η = ξ)

private def genericPointLift :
    FiniteAlgebraSchemePoints (K := Q) (Ω := Ω) (A := K) ≃ (finiteEtaleGeometricFiber ξ).obj Y where
  toFun p := ⟨p.val ≫ P, by rw [Category.assoc,D.w,←Category.assoc,p.property,hξ]⟩
  invFun p := ⟨D.lift p.val (Spec.map (CommRingCat.ofHom (algebraMap Q Ω))) (p.property.trans hξ.symm),D.lift_snd ..⟩
  left_inv p := by
    apply Subtype.ext
    apply D.hom_ext
    · exact D.lift_fst ..
    · exact (D.lift_snd ..).trans p.property.symm
  right_inv p := Subtype.ext (D.lift_fst ..)

def genericPointEquiv : (K →ₐ[Q] Ω) ≃ (finiteEtaleGeometricFiber ξ).obj Y :=
  finiteAlgebraSchemePointEquiv.symm.trans (genericPointLift Y η P D ξ hξ)

theorem genericPointEquiv_val (i : K →ₐ[Q] Ω) :
    (genericPointEquiv Y η P D ξ hξ i).val = Spec.map (CommRingCat.ofHom i.toRingHom) ≫ P := rfl

end Suzuki.GrossPlane
