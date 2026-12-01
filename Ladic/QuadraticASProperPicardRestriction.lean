/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.QuadraticASProperIdealCartier
import Ladic.NativeEllipticAffineClassNormalForm
import Ladic.NativeOpenCartierIdealTilde
import Ladic.NativeAffineRingPicardModuleClass
import Ladic.NativeGeometricPicardPullbackAdd

/- Affine Picard coordinates and unconditional surjectivity of
restriction from the same proper Gaussian Picard group. The affine
elliptic-point equivalence uses the proved ideal-class normal form. Each
proper lift is constructed from a closed Cartier ideal. Classification
of the infinity kernel remains separate. -/
noncomputable section
namespace Ladic.GaussianProper
open Polynomial CategoryTheory AlgebraicGeometry
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {K : Type} [Field K] [CharP K 3]

def affinePicardEquiv : Additive (ClassGroup (AffineAlgebra K)) ≃+
    NativeGeometricPicard (affine (K := K)) :=
  (ClassGroup.equivPic (AffineAlgebra K)).toAdditive.trans
    (nativeAffineRingPicardEquiv (AffineAlgebra K))

def picardRestriction : NativeGeometricPicard (curve (K := K)) →+
    Additive (ClassGroup (AffineAlgebra K)) :=
  (affinePicardEquiv (K := K)).symm.toAddMonoidHom.comp
    (nativeGeometricPicardPullbackHom (affineInclusion (K := K)))

theorem picardRestriction_affine_coordinate (x : NativeGeometricPicard (curve (K := K))) :
    affinePicardEquiv (picardRestriction x) = nativeGeometricPicardPullback affineInclusion x :=
  (affinePicardEquiv (K := K)).apply_symm_apply _

theorem picardRestriction_zero_iff (x : NativeGeometricPicard (curve (K := K))) :
    picardRestriction x = 0 ↔ nativeGeometricPicardPullback affineInclusion x = 0 := by
  constructor
  · intro hx
    have he := picardRestriction_affine_coordinate x
    rw [hx, map_zero] at he
    exact he.symm
  · intro hx
    apply (affinePicardEquiv (K := K)).injective
    rw [picardRestriction_affine_coordinate, hx, map_zero]

theorem picardRestriction_surjective : Function.Surjective (picardRestriction (K := K)) := by
  let A := AffineAlgebra K
  intro x
  let p := (ClassGroup.equivPic A) x.toMul
  obtain ⟨I, ⟨e⟩⟩ := Module.Invertible.exists_linearEquiv_ideal A p
  letI : Module.Invertible A I := Module.Invertible.congr e
  have hI : I ≠ ⊥ := by
    intro h
    letI : Subsingleton I := Submodule.subsingleton_iff_eq_bot.mpr h
    exact zero_ne_one (FaithfulSMul.eq_of_smul_eq_smul
      (fun s : I => Subsingleton.elim ((0 : A) • s) ((1 : A) • s)))
  let D := affineIdealCartier I hI
  let L := effectiveCartierNativeLine D
  let j := affineInclusion (K := K)
  let y := nativeGeometricPicardMk _ L
  have hp : CommRing.Pic.mk A I = p := CommRing.Pic.mk_eq_iff.mpr ⟨e.symm⟩
  have hi : nativeGeometricPicardPullback j y = nativeGeometricPicardMk (affine (K := K))
      (nativeAffineInvertibleModuleLine A (ModuleCat.of A I)) := by
    rw [nativeGeometricPicardPullback_mk]
    apply (nativeGeometricPicardMk_eq_iff _ _ _).mpr
    exact ⟨((Scheme.Modules.restrictFunctorIsoPullback j).app
      (idealSheafModule D.idealSheaf)).symm ≪≫
      (nativeOpenCartierIdealModuleTildeIso j D I (affineIdealExtension_affine I)).symm⟩
  refine ⟨y, ?_⟩
  apply (affinePicardEquiv (K := K)).injective
  rw [picardRestriction_affine_coordinate, hi]
  exact (nativeAffineRingPicardEquiv_mk A (ModuleCat.of A I)).symm.trans
    (congrArg (fun q : CommRing.Pic A => nativeAffineRingPicardEquiv A (Additive.ofMul q)) hp)

variable [IsAlgClosed K]

def ellipticAffineClassEquiv : (quadraticASWeierstrass K).toAffine.Point ≃+
    Additive (ClassGroup (AffineAlgebra K)) :=
  (Ladic.ellipticAffineClassEquiv (quadraticASWeierstrass K).toAffine).trans
    (ClassGroup.mulEquiv (affineEllipticEquiv K).symm.toRingEquiv).toAdditive

def ellipticAffinePicardEquiv : (quadraticASWeierstrass K).toAffine.Point ≃+
    NativeGeometricPicard (affine (K := K)) :=
  (ellipticAffineClassEquiv (K := K)).trans affinePicardEquiv

end Ladic.GaussianProper
