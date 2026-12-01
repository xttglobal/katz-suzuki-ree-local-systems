/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ActualFreeTorsorGenericPoint

/-! Surjectivity of the free Ree torsor's geometric monodromy. Generic
absolute Galois automorphisms give natural automorphisms of the
finite-étale geometric fiber functor. Their evaluation on the torsor
agrees with the already proved full Ree Galois quotient. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic
variable (n : ℕ)

def reeGenericGaloisSpecIso
    (σ : reeGenericClosure n ≃ₐ[reeInvariantField n] reeGenericClosure n) :
    Spec (.of (reeGenericClosure n)) ≅ Spec (.of (reeGenericClosure n)) :=
  Scheme.Spec.mapIso σ.toRingEquiv.toCommRingCatIso.op

private theorem reeGenericGaloisSpecIso_embedding
    (σ : reeGenericClosure n ≃ₐ[reeInvariantField n] reeGenericClosure n) :
    Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (embeddedField n) (reeGenericClosure n))) =
    Spec.map (CommRingCat.ofHom (algebraMap (embeddedField n) (reeGenericClosure n))) ≫
      Spec.map (CommRingCat.ofHom
        (matrixFieldAction n (reeGenericGaloisQuotient n σ)).toRingEquiv.toRingHom) := by
  let a : CommRingCat.of (embeddedField n) ⟶ CommRingCat.of (reeGenericClosure n) :=
    CommRingCat.ofHom (algebraMap (embeddedField n) (reeGenericClosure n))
  let τ : CommRingCat.of (embeddedField n) ⟶ CommRingCat.of (embeddedField n) :=
    CommRingCat.ofHom (matrixFieldAction n (reeGenericGaloisQuotient n σ)).toRingEquiv.toRingHom
  let s : CommRingCat.of (reeGenericClosure n) ⟶ CommRingCat.of (reeGenericClosure n) :=
    CommRingCat.ofHom σ.toRingEquiv.toRingHom
  have h : a ≫ s = τ ≫ a := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact (reeGenericGaloisQuotient_action n σ x).symm
  change Spec.map s ≫ Spec.map a = Spec.map a ≫ Spec.map τ
  exact (Spec.map_comp a s).symm.trans
    ((congrArg (fun f => Spec.map f) h).trans (Spec.map_comp τ a))

theorem reeGenericGaloisSpecIso_freePoint
    (σ : reeGenericClosure n ≃ₐ[reeInvariantField n] reeGenericClosure n) :
    (reeGenericGaloisSpecIso n σ).hom ≫ reeFreeGenericPoint n =
      reeFreeGenericPoint n ≫ reeFreeActionHom n (reeGenericGaloisQuotient n σ)⁻¹ := by
  apply (cancel_mono (reeFreeSourceOpen n).ι).mp
  rw [Category.assoc, reeFreeGenericPoint_fac, Category.assoc,
    reeFreeActionHom_fac, ← Category.assoc, reeFreeGenericPoint_fac]
  change Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom) ≫
      (Spec.map (CommRingCat.ofHom
        (algebraMap (embeddedField n) (reeGenericClosure n))) ≫ equationGenericPoint n) =
    (Spec.map (CommRingCat.ofHom
        (algebraMap (embeddedField n) (reeGenericClosure n))) ≫ equationGenericPoint n) ≫ _
  have hg : equationGenericPoint n ≫
      (matrixCurveAction n (reeGenericGaloisQuotient n σ)⁻¹).hom =
      Spec.map (CommRingCat.ofHom
        (matrixFieldAction n (reeGenericGaloisQuotient n σ)).toRingEquiv.toRingHom) ≫
          equationGenericPoint n := by
    simpa only [map_inv, inv_inv] using
      matrixCurveAction_generic n (reeGenericGaloisQuotient n σ)⁻¹
  rw [Category.assoc, hg, ← Category.assoc, ← Category.assoc]
  exact congrArg (fun f => f ≫ equationGenericPoint n)
    (reeGenericGaloisSpecIso_embedding n σ)

theorem reeGenericGaloisSpecIso_freeBase
    (σ : reeGenericClosure n ≃ₐ[reeInvariantField n] reeGenericClosure n) :
    (reeGenericGaloisSpecIso n σ).hom ≫ reeFreeFiberBasePoint n (reeFreeGenericPoint n) =
      reeFreeFiberBasePoint n (reeFreeGenericPoint n) := by
  rw [reeFreeFiberBasePoint, ← Category.assoc, reeGenericGaloisSpecIso_freePoint,
    Category.assoc, reeFreeActionHom_cover]

def reeGenericGaloisFiberAutomorphism
    (σ : reeGenericClosure n ≃ₐ[reeInvariantField n] reeGenericClosure n) :
    reeFreeGeometricFundamentalGroup n :=
  finiteEtaleFiberPrecompose (reeFreeFiberBasePoint n (reeFreeGenericPoint n))
    (reeGenericGaloisSpecIso n σ) (reeGenericGaloisSpecIso_freeBase n σ)

theorem reeFreeGeometricMonodromy_genericGalois
    (σ : reeGenericClosure n ≃ₐ[reeInvariantField n] reeGenericClosure n) :
    reeFreeGeometricMonodromy n (reeGenericGaloisFiberAutomorphism n σ) =
      reeGenericGaloisQuotient n σ := by
  let F := finiteEtaleGeometricFiber (reeFreeFiberBasePoint n (reeFreeGenericPoint n))
  let Y := reeFreeFiniteEtaleObject n
  let p := reeFreeFiberPoint n (reeFreeGenericPoint n)
  let e := torsorFiberEquiv F Y (reeFreeFiniteEtaleDeckAction n) p
    (reeFreeFiniteEtaleFiber_regular n (reeFreeGenericPoint n))
  have h : (reeGenericGaloisFiberAutomorphism n σ).hom.app Y p =
      e (reeGenericGaloisQuotient n σ)⁻¹ := by
    apply Subtype.ext
    exact reeGenericGaloisSpecIso_freePoint n σ
  change (e.symm ((reeGenericGaloisFiberAutomorphism n σ).hom.app Y p))⁻¹ = _
  rw [h, Equiv.symm_apply_apply, inv_inv]

theorem reeFreeGeometricMonodromy_surjective :
    Function.Surjective (reeFreeGeometricMonodromy n) := by
  intro g
  obtain ⟨σ, hσ⟩ := reeGenericGaloisQuotient_surjective n g
  exact ⟨reeGenericGaloisFiberAutomorphism n σ,
    (reeFreeGeometricMonodromy_genericGalois n σ).trans hσ⟩

end Ree.RationalEquationField
