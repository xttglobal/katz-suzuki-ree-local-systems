/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ActualDualNumberAlgebraBaseChange
import Mathlib.AlgebraicGeometry.Pullbacks

/-! The affine scheme fiber product with Spec K[epsilon] is identified
with Spec A[epsilon], with its first projection. -/
noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
universe u
variable (K A : Type u) [CommRing K] [CommRing A] [Algebra K A]

def actualDualNumberRightBaseChangeAlgEquiv :
    A ⊗[K] DualNumber K ≃ₐ[K] DualNumber A :=
  (Algebra.TensorProduct.comm K A (DualNumber K)).trans
    (actualDualNumberBaseChangeAlgEquiv K A)

theorem actualDualNumberRightBaseChangeAlgEquiv_tmul (a : A) (r : DualNumber K) :
    actualDualNumberRightBaseChangeAlgEquiv K A (a ⊗ₜ[K] r) =
      (⟨r.fst • a, r.snd • a⟩ : DualNumber A) := by
  simp [actualDualNumberRightBaseChangeAlgEquiv, actualDualNumberBaseChangeAlgEquiv_tmul]

def actualDualNumberSchemeBaseChangeIso :
    pullback (Spec.map (CommRingCat.ofHom (algebraMap K A)))
      (Spec.map (CommRingCat.ofHom (algebraMap K (DualNumber K)))) ≅
        Spec (CommRingCat.of (DualNumber A)) :=
  pullbackSpecIso K A (DualNumber K) ≪≫
    Scheme.Spec.mapIso
      ((actualDualNumberRightBaseChangeAlgEquiv K A).symm.toRingEquiv.toCommRingCatIso.op)

theorem actualDualNumberSchemeBaseChangeIso_inv_fst :
    (actualDualNumberSchemeBaseChangeIso K A).inv ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom A A)) := by
  change (Spec.map (CommRingCat.ofHom
      (actualDualNumberRightBaseChangeAlgEquiv K A).toRingHom) ≫
    (pullbackSpecIso K A (DualNumber K)).inv) ≫ pullback.fst _ _ = _
  rw [Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change actualDualNumberRightBaseChangeAlgEquiv K A
    (a ⊗ₜ[K] (1 : DualNumber K)) = TrivSqZeroExt.inl a
  rw [actualDualNumberRightBaseChangeAlgEquiv_tmul]
  apply TrivSqZeroExt.ext <;> simp

end Ladic
