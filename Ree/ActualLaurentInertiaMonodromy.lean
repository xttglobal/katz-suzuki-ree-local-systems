/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ActualLaurentInertiaFieldPoint

/-! A correct local quotient diagram on the original Ree torsor. The
absolute Galois group of the Laurent field acts naturally on all
finite-etale geometric fibers at the Laurent closure point. Its torsor
evaluation is the matrix Borel inclusion of the already proved surjective
local Borel quotient. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic
variable (n : ℕ)

def reeLaurentGaloisSpecIso
    (σ : reeLaurentClosure n ≃ₐ[LaurentTower.Base n] reeLaurentClosure n) :
    Spec (.of (reeLaurentClosure n)) ≅ Spec (.of (reeLaurentClosure n)) :=
  Scheme.Spec.mapIso σ.toRingEquiv.toCommRingCatIso.op

private theorem reeLaurentGaloisSpecIso_embedding
    (σ : reeLaurentClosure n ≃ₐ[LaurentTower.Base n] reeLaurentClosure n) :
    Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (reeEquationToLaurentClosure n)) =
    Spec.map (CommRingCat.ofHom (reeEquationToLaurentClosure n)) ≫
      Spec.map (CommRingCat.ofHom
        (matrixFieldAction n (matrixGroupBorel n (reeLaurentInertiaQuotient n σ))).toRingEquiv.toRingHom) := by
  let a : CommRingCat.of (embeddedField n) ⟶ CommRingCat.of (reeLaurentClosure n) :=
    CommRingCat.ofHom (reeEquationToLaurentClosure n)
  let τ : CommRingCat.of (embeddedField n) ⟶ CommRingCat.of (embeddedField n) :=
    CommRingCat.ofHom (matrixFieldAction n (matrixGroupBorel n (reeLaurentInertiaQuotient n σ))).toRingEquiv.toRingHom
  let s : CommRingCat.of (reeLaurentClosure n) ⟶ CommRingCat.of (reeLaurentClosure n) :=
    CommRingCat.ofHom σ.toRingEquiv.toRingHom
  have h : a ≫ s = τ ≫ a := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact (reeLaurentInertiaQuotient_action n σ x).symm
  change Spec.map s ≫ Spec.map a = Spec.map a ≫ Spec.map τ
  exact (Spec.map_comp a s).symm.trans
    ((congrArg (fun f => Spec.map f) h).trans (Spec.map_comp τ a))

theorem reeLaurentGaloisSpecIso_freePoint
    (σ : reeLaurentClosure n ≃ₐ[LaurentTower.Base n] reeLaurentClosure n) :
    (reeLaurentGaloisSpecIso n σ).hom ≫ reeLaurentFreePoint n =
      reeLaurentFreePoint n ≫ reeFreeActionHom n (matrixGroupBorel n (reeLaurentInertiaQuotient n σ))⁻¹ := by
  apply (cancel_mono (reeFreeSourceOpen n).ι).mp
  change ((reeLaurentGaloisSpecIso n σ).hom ≫
      reeFreeFieldPoint n (reeEquationToLaurentClosure n)) ≫ (reeFreeSourceOpen n).ι =
    (reeFreeFieldPoint n (reeEquationToLaurentClosure n) ≫
      reeFreeActionHom n (matrixGroupBorel n (reeLaurentInertiaQuotient n σ))⁻¹) ≫
        (reeFreeSourceOpen n).ι
  rw [Category.assoc, reeFreeFieldPoint_fac, Category.assoc,
    reeFreeActionHom_fac, ← Category.assoc, reeFreeFieldPoint_fac]
  change Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom) ≫
      (Spec.map (CommRingCat.ofHom
        (reeEquationToLaurentClosure n)) ≫ equationGenericPoint n) =
    (Spec.map (CommRingCat.ofHom
        (reeEquationToLaurentClosure n)) ≫ equationGenericPoint n) ≫ _
  have hg : equationGenericPoint n ≫
      (matrixCurveAction n (matrixGroupBorel n (reeLaurentInertiaQuotient n σ))⁻¹).hom =
      Spec.map (CommRingCat.ofHom
        (matrixFieldAction n (matrixGroupBorel n (reeLaurentInertiaQuotient n σ))).toRingEquiv.toRingHom) ≫
          equationGenericPoint n := by
    simpa only [map_inv, inv_inv] using
      matrixCurveAction_generic n (matrixGroupBorel n (reeLaurentInertiaQuotient n σ))⁻¹
  rw [Category.assoc, hg, ← Category.assoc, ← Category.assoc]
  exact congrArg (fun f => f ≫ equationGenericPoint n)
    (reeLaurentGaloisSpecIso_embedding n σ)

theorem reeLaurentGaloisSpecIso_freeBase
    (σ : reeLaurentClosure n ≃ₐ[LaurentTower.Base n] reeLaurentClosure n) :
    (reeLaurentGaloisSpecIso n σ).hom ≫ reeFreeFiberBasePoint n (reeLaurentFreePoint n) =
      reeFreeFiberBasePoint n (reeLaurentFreePoint n) := by
  rw [reeFreeFiberBasePoint, ← Category.assoc, reeLaurentGaloisSpecIso_freePoint,
    Category.assoc, reeFreeActionHom_cover]

def reeLaurentGaloisFiberAutomorphism
    (σ : reeLaurentClosure n ≃ₐ[LaurentTower.Base n] reeLaurentClosure n) :
    reeLaurentFreeFundamentalGroup n :=
  finiteEtaleFiberPrecompose (reeFreeFiberBasePoint n (reeLaurentFreePoint n))
    (reeLaurentGaloisSpecIso n σ) (reeLaurentGaloisSpecIso_freeBase n σ)

theorem reeLaurentFreeMonodromy_localGalois
    (σ : reeLaurentClosure n ≃ₐ[LaurentTower.Base n] reeLaurentClosure n) :
    reeLaurentFreeMonodromy n (reeLaurentGaloisFiberAutomorphism n σ) =
      matrixGroupBorel n (reeLaurentInertiaQuotient n σ) := by
  let F := finiteEtaleGeometricFiber (reeFreeFiberBasePoint n (reeLaurentFreePoint n))
  let Y := reeFreeFiniteEtaleObject n
  let p := reeFreeFiberPoint n (reeLaurentFreePoint n)
  let e := torsorFiberEquiv F Y (reeFreeFiniteEtaleDeckAction n) p
    (reeFreeFiniteEtaleFiber_regular n (reeLaurentFreePoint n))
  have h : (reeLaurentGaloisFiberAutomorphism n σ).hom.app Y p =
      e (matrixGroupBorel n (reeLaurentInertiaQuotient n σ))⁻¹ := by
    apply Subtype.ext
    exact reeLaurentGaloisSpecIso_freePoint n σ
  change (e.symm ((reeLaurentGaloisFiberAutomorphism n σ).hom.app Y p))⁻¹ = _
  rw [h, Equiv.symm_apply_apply, inv_inv]

def reeLaurentInertiaToFundamentalGroup :
    ReeLaurentAbsoluteGaloisGroup n →* reeLaurentFreeFundamentalGroup n where
  toFun := reeLaurentGaloisFiberAutomorphism n
  map_one' := by
    apply Iso.ext
    apply NatTrans.ext
    funext Y
    apply ConcreteCategory.hom_ext
    intro p
    apply Subtype.ext
    change Spec.map (CommRingCat.ofHom (RingHom.id (reeLaurentClosure n))) ≫ p.val = p.val
    change Spec.map (𝟙 (CommRingCat.of (reeLaurentClosure n))) ≫ p.val = p.val
    rw [Spec.map_id, Category.id_comp]
  map_mul' σ τ := by
    apply Iso.ext
    apply NatTrans.ext
    funext Y
    apply ConcreteCategory.hom_ext
    intro p
    apply Subtype.ext
    change Spec.map (CommRingCat.ofHom (σ * τ).toRingHom) ≫ p.val =
      Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
        (Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ p.val)
    rw [← Category.assoc]
    exact congrArg (fun f => f ≫ p.val)
      (Spec.map_comp (CommRingCat.ofHom τ.toRingHom) (CommRingCat.ofHom σ.toRingHom))

theorem reeLaurentInertiaToFundamentalGroup_quotient :
    (reeLaurentFreeMonodromy n).comp (reeLaurentInertiaToFundamentalGroup n) =
      (matrixGroupBorel n).comp (reeLaurentInertiaQuotient n) := by
  apply MonoidHom.ext
  intro σ
  exact reeLaurentFreeMonodromy_localGalois n σ

end Ree.RationalEquationField
