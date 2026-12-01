/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ActualGmProetaleTorsor
public import Ree.ActualMarkedGmGenericBasepoint

/-! The original retained marked equation cover, with its finite-etale fiber,
deck action, and generic Galois quotient. Every point is the original cover
point; the marked global quotient coordinate is retained. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def reeMarkedGmFiniteEtaleObject {n : ℕ} (hn : 1 ≤ n) : FiniteEtaleOver (actualGm n) :=
  MorphismProperty.Over.mk ⊤ (reeActualMarkedGmCover hn) ⟨inferInstance, inferInstance⟩

def reeMarkedGmDeckAction {n : ℕ} (hn : 1 ≤ n) :
    ReeMatrixGroup n →* Aut (reeMarkedGmFiniteEtaleObject hn) where
  toFun g := MorphismProperty.Over.isoMk (reeFreeAction n g) (by
    change reeFreeActionHom n g ≫ (reeFreeCover n ≫ (reeGmMarkedNormalization hn).openIso.hom) = _
    rw [← Category.assoc, reeFreeActionHom_cover]
    rfl)
  map_one' := by
    apply Iso.ext
    apply MorphismProperty.Over.Hom.ext
    exact reeFreeActionHom_one n
  map_mul' g h := by
    apply Iso.ext
    apply MorphismProperty.Over.Hom.ext
    exact reeFreeActionHom_mul n g h

def reeMarkedGmBasePoint {n : ℕ} (hn : 1 ≤ n) :
    Spec (.of (reeGenericClosure n)) ⟶ actualGm n :=
  reeFreeGenericPoint n ≫ reeActualMarkedGmCover hn

def reeMarkedGmFiberPoint {n : ℕ} (hn : 1 ≤ n) :
    (finiteEtaleGeometricFiber (reeMarkedGmBasePoint hn)).obj
      (reeMarkedGmFiniteEtaleObject hn) := ⟨reeFreeGenericPoint n, rfl⟩

theorem reeMarkedGmFiber_regular {n : ℕ} (hn : 1 ≤ n) :
    Function.Bijective (fun g : ReeMatrixGroup n =>
      (finiteEtaleGeometricFiber (reeMarkedGmBasePoint hn)).map
        (reeMarkedGmDeckAction hn g).hom (reeMarkedGmFiberPoint hn)) := by
  constructor
  · intro g h he
    have hv := congrArg Subtype.val he
    apply (reeFreeFiniteEtaleFiber_regular n (reeFreeGenericPoint n)).1
    apply Subtype.ext
    exact hv
  · intro r
    have hr : r.val ≫ reeFreeCover n = reeFreeFiberBasePoint n (reeFreeGenericPoint n) := by
      apply (cancel_mono (reeGmMarkedNormalization hn).openIso.hom).mp
      change (r.val ≫ reeFreeCover n) ≫ (reeGmMarkedNormalization hn).openIso.hom =
        (reeFreeGenericPoint n ≫ reeFreeCover n) ≫ (reeGmMarkedNormalization hn).openIso.hom
      rw [Category.assoc, Category.assoc]
      exact r.property
    obtain ⟨g, hg⟩ := (reeFreeFiniteEtaleFiber_regular n (reeFreeGenericPoint n)).2 ⟨r.val, hr⟩
    have hv := congrArg Subtype.val hg
    exact ⟨g, Subtype.ext hv⟩

def reeMarkedGmMonodromy {n : ℕ} (hn : 1 ≤ n) :
    FiniteEtaleFundamentalGroup (reeMarkedGmBasePoint hn) →* ReeMatrixGroup n :=
  torsorFiberMonodromy (finiteEtaleGeometricFiber (reeMarkedGmBasePoint hn))
    (reeMarkedGmFiniteEtaleObject hn) (reeMarkedGmDeckAction hn)
    (reeMarkedGmFiberPoint hn) (reeMarkedGmFiber_regular hn)

def reeMarkedGmGenericGaloisFiberAutomorphism {n : ℕ} (hn : 1 ≤ n)
    (σ : reeGenericClosure n ≃ₐ[reeInvariantField n] reeGenericClosure n) :
    FiniteEtaleFundamentalGroup (reeMarkedGmBasePoint hn) :=
  finiteEtaleFiberPrecompose (reeMarkedGmBasePoint hn) (reeGenericGaloisSpecIso n σ) (by
    simpa only [reeMarkedGmBasePoint, reeActualMarkedGmCover, reeFreeFiberBasePoint, Category.assoc] using
      congrArg (fun f => f ≫ (reeGmMarkedNormalization hn).openIso.hom)
        (reeGenericGaloisSpecIso_freeBase n σ))

theorem reeMarkedGmMonodromy_genericGalois {n : ℕ} (hn : 1 ≤ n)
    (σ : reeGenericClosure n ≃ₐ[reeInvariantField n] reeGenericClosure n) :
    reeMarkedGmMonodromy hn (reeMarkedGmGenericGaloisFiberAutomorphism hn σ) =
      reeGenericGaloisQuotient n σ := by
  let F := finiteEtaleGeometricFiber (reeMarkedGmBasePoint hn)
  let Y := reeMarkedGmFiniteEtaleObject hn
  let p := reeMarkedGmFiberPoint hn
  let e := torsorFiberEquiv F Y (reeMarkedGmDeckAction hn) p (reeMarkedGmFiber_regular hn)
  have h : (reeMarkedGmGenericGaloisFiberAutomorphism hn σ).hom.app Y p =
      e (reeGenericGaloisQuotient n σ)⁻¹ := by
    apply Subtype.ext
    exact reeGenericGaloisSpecIso_freePoint n σ
  change (e.symm ((reeMarkedGmGenericGaloisFiberAutomorphism hn σ).hom.app Y p))⁻¹ = _
  rw [h, Equiv.symm_apply_apply, inv_inv]

theorem reeMarkedGmMonodromy_surjective {n : ℕ} (hn : 1 ≤ n) :
    Function.Surjective (reeMarkedGmMonodromy hn) := by
  intro g
  obtain ⟨σ, hσ⟩ := reeGenericGaloisQuotient_surjective n g
  exact ⟨reeMarkedGmGenericGaloisFiberAutomorphism hn σ,
    (reeMarkedGmMonodromy_genericGalois hn σ).trans hσ⟩

end Ree.RationalEquationField
