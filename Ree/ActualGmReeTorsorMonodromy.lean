/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ActualFreeBaseGm
public import Ree.ActualFreeTorsorMonodromySurjective

/-! The original free Ree cover as a finite-etale torsor directly over
standard Gm over the original algebraically closed constants. Its
geometric fundamental group is the automorphism group of the finite-etale
fiber functor on standard Gm; its Ree quotient is surjective. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

abbrev actualGm (n : ℕ) := Spec (.of (LaurentPolynomial (LaurentTower.Constants n)))

def reeActualGmCover {n : ℕ} (hn : 1 ≤ n) :
    (reeFreeSourceOpen n).toScheme ⟶ actualGm n :=
  reeFreeCover n ≫ (reeFreeBaseGmIso hn).hom

instance reeActualGmCover_finite {n : ℕ} (hn : 1 ≤ n) : IsFinite (reeActualGmCover hn) :=
  inferInstanceAs (IsFinite (reeFreeCover n ≫ (reeFreeBaseGmIso hn).hom))

instance reeActualGmCover_etale {n : ℕ} (hn : 1 ≤ n) : Etale (reeActualGmCover hn) :=
  inferInstanceAs (Etale (reeFreeCover n ≫ (reeFreeBaseGmIso hn).hom))

theorem reeActualGmCover_constants {n : ℕ} (hn : 1 ≤ n) :
    reeActualGmCover hn ≫ Spec.map (CommRingCat.ofHom
      (algebraMap (LaurentTower.Constants n) (LaurentPolynomial (LaurentTower.Constants n)))) =
      (reeFreeSourceOpen n).ι ≫ equationStructure n := by
  rw [reeActualGmCover, Category.assoc, reeFreeBaseGmIso_constants, ← Category.assoc]
  rw [show reeFreeCover n ≫ (reeFreeBaseOpen n).ι =
      (reeFreeSourceOpen n).ι ≫ reeQuotientCurve n by
    exact morphismRestrict_ι _ _]
  rw [Category.assoc, reeQuotientCurve_over_constants]

def reeActualGmFiniteEtaleObject {n : ℕ} (hn : 1 ≤ n) : FiniteEtaleOver (actualGm n) :=
  MorphismProperty.Over.mk ⊤ (reeActualGmCover hn) ⟨inferInstance, inferInstance⟩

def reeActualGmDeckAction {n : ℕ} (hn : 1 ≤ n) :
    ReeMatrixGroup n →* Aut (reeActualGmFiniteEtaleObject hn) where
  toFun g := MorphismProperty.Over.isoMk (reeFreeAction n g) (by
    change reeFreeActionHom n g ≫ (reeFreeCover n ≫ (reeFreeBaseGmIso hn).hom) = _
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

def reeActualGmBasePoint {n : ℕ} (hn : 1 ≤ n) :
    Spec (.of (reeGenericClosure n)) ⟶ actualGm n :=
  reeFreeGenericPoint n ≫ reeActualGmCover hn

def reeActualGmFiberPoint {n : ℕ} (hn : 1 ≤ n) :
    (finiteEtaleGeometricFiber (reeActualGmBasePoint hn)).obj
      (reeActualGmFiniteEtaleObject hn) := ⟨reeFreeGenericPoint n, rfl⟩

theorem reeActualGmFiber_regular {n : ℕ} (hn : 1 ≤ n) :
    Function.Bijective (fun g : ReeMatrixGroup n =>
      (finiteEtaleGeometricFiber (reeActualGmBasePoint hn)).map
        (reeActualGmDeckAction hn g).hom (reeActualGmFiberPoint hn)) := by
  constructor
  · intro g h he
    have hv := congrArg Subtype.val he
    apply (reeFreeFiniteEtaleFiber_regular n (reeFreeGenericPoint n)).1
    apply Subtype.ext
    exact hv
  · intro r
    have hr : r.val ≫ reeFreeCover n = reeFreeFiberBasePoint n (reeFreeGenericPoint n) := by
      apply (cancel_mono (reeFreeBaseGmIso hn).hom).mp
      change (r.val ≫ reeFreeCover n) ≫ (reeFreeBaseGmIso hn).hom =
        (reeFreeGenericPoint n ≫ reeFreeCover n) ≫ (reeFreeBaseGmIso hn).hom
      rw [Category.assoc, Category.assoc]
      exact r.property
    obtain ⟨g, hg⟩ := (reeFreeFiniteEtaleFiber_regular n (reeFreeGenericPoint n)).2 ⟨r.val, hr⟩
    have hv := congrArg Subtype.val hg
    exact ⟨g, Subtype.ext hv⟩

def reeActualGmFundamentalGroup {n : ℕ} (hn : 1 ≤ n) :=
  FiniteEtaleFundamentalGroup (reeActualGmBasePoint hn)

instance reeActualGmFundamentalGroup_group {n : ℕ} (hn : 1 ≤ n) :
    Group (reeActualGmFundamentalGroup hn) := inferInstanceAs
      (Group (FiniteEtaleFundamentalGroup (reeActualGmBasePoint hn)))

def reeActualGmMonodromy {n : ℕ} (hn : 1 ≤ n) :
    reeActualGmFundamentalGroup hn →* ReeMatrixGroup n :=
  torsorFiberMonodromy (finiteEtaleGeometricFiber (reeActualGmBasePoint hn))
    (reeActualGmFiniteEtaleObject hn) (reeActualGmDeckAction hn)
    (reeActualGmFiberPoint hn) (reeActualGmFiber_regular hn)

def reeActualGmGenericGaloisFiberAutomorphism {n : ℕ} (hn : 1 ≤ n)
    (σ : reeGenericClosure n ≃ₐ[reeInvariantField n] reeGenericClosure n) :
    reeActualGmFundamentalGroup hn :=
  finiteEtaleFiberPrecompose (reeActualGmBasePoint hn) (reeGenericGaloisSpecIso n σ) (by
    simpa only [reeActualGmBasePoint, reeActualGmCover, reeFreeFiberBasePoint, Category.assoc] using
      congrArg (fun f => f ≫ (reeFreeBaseGmIso hn).hom)
        (reeGenericGaloisSpecIso_freeBase n σ))

theorem reeActualGmMonodromy_genericGalois {n : ℕ} (hn : 1 ≤ n)
    (σ : reeGenericClosure n ≃ₐ[reeInvariantField n] reeGenericClosure n) :
    reeActualGmMonodromy hn (reeActualGmGenericGaloisFiberAutomorphism hn σ) =
      reeGenericGaloisQuotient n σ := by
  let F := finiteEtaleGeometricFiber (reeActualGmBasePoint hn)
  let Y := reeActualGmFiniteEtaleObject hn
  let p := reeActualGmFiberPoint hn
  let e := torsorFiberEquiv F Y (reeActualGmDeckAction hn) p (reeActualGmFiber_regular hn)
  have h : (reeActualGmGenericGaloisFiberAutomorphism hn σ).hom.app Y p =
      e (reeGenericGaloisQuotient n σ)⁻¹ := by
    apply Subtype.ext
    exact reeGenericGaloisSpecIso_freePoint n σ
  change (e.symm ((reeActualGmGenericGaloisFiberAutomorphism hn σ).hom.app Y p))⁻¹ = _
  rw [h, Equiv.symm_apply_apply, inv_inv]

theorem reeActualGmMonodromy_surjective {n : ℕ} (hn : 1 ≤ n) :
    Function.Surjective (reeActualGmMonodromy hn) := by
  intro g
  obtain ⟨σ, hσ⟩ := reeGenericGaloisQuotient_surjective n g
  exact ⟨reeActualGmGenericGaloisFiberAutomorphism hn σ,
    (reeActualGmMonodromy_genericGalois hn σ).trans hσ⟩

end Ree.RationalEquationField
