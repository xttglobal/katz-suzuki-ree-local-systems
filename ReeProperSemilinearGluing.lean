/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeProperSemilinearOverlap

/-! Semilinear automorphisms on the two affine charts of the Ree cubic compactification. -/
noncomputable section
namespace Ree.ProperSemilinear
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic Ree.InfinityChart
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000

def specIsoRing {R : Type} [CommRing R] (a : R ≃+* R) : Spec (.of R) ≅ Spec (.of R) :=
  Scheme.Spec.mapIso a.toCommRingCatIso.op

theorem specIsoRing_square {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (a : R ≃+* R) (b : S ≃+* S) (h : ∀ z, b (f z) = f (a z)) :
    Spec.map (CommRingCat.ofHom f) ≫ (specIsoRing a).hom =
      (specIsoRing b).hom ≫ Spec.map (CommRingCat.ofHom f) := by
  change Spec.map (CommRingCat.ofHom f) ≫ Spec.map (CommRingCat.ofHom a.toRingHom) =
    Spec.map (CommRingCat.ofHom b.toRingHom) ≫ Spec.map (CommRingCat.ofHom f)
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun e : R →+* S => Spec.map (CommRingCat.ofHom e)) (RingHom.ext fun z => (h z).symm)

variable {K : Type} [Field K] [CharP K 3] {n : ℕ} {s : K}
namespace AffineAction
variable (t : AffineAction n s) (hs : s ≠ 0)
local notation "B" => CoordinateAlgebra n s
local notation "O" => OverlapAlgebra n s
local notation "g" => infinityToOverlapAlg n s hs

/-- The gluing ring embeds the infinity chart because the cubic is monic over K[u]. -/
theorem infinityToOverlap_injective : Function.Injective (g) := by
  letI := overlapInfinityAlgebra n s hs
  letI : IsLocalization.Away (infinityU n s) O := infinityOverlapMap_localization n s hs
  have hu : infinityU n s ∈ nonZeroDivisors B := by
    apply mem_nonZeroDivisors_iff_left.mpr
    intro z hz
    apply (smul_eq_zero_iff_right (m := z) (Polynomial.X_ne_zero (R := K))).mp
    exact (Algebra.smul_def X z).trans hz
  exact IsLocalization.injective O (Submonoid.powers_le.mpr hu)

def infinityAction : B ≃+* B :=
  restrictRange (g).toRingHom (infinityToOverlap_injective hs) t.overlapAction
    (t.preservesInfinityRange hs) (fun z => by rw [← t.overlap_inverse]; exact t.inverse.preservesInfinityRange hs z)

theorem infinityAction_factor (z : B) : g (t.infinityAction hs z) = t.overlapAction (g z) :=
  restrictRange_apply (g).toRingHom _ _ _ _ z

theorem infinityAction_constants (c : K) :
    t.infinityAction hs (algebraMap K B c) = algebraMap K B (t.σ c) := by
  apply infinityToOverlap_injective hs
  rw [t.infinityAction_factor,AlgHom.commutes,t.overlap_constants,AlgHom.commutes]

def properAction : gluedCurve n s hs ≅ gluedCurve n s hs :=
  glueSchemeIso (toAffine n s) (toInfinity n s hs)
    (specIsoRing t.a) (specIsoRing (t.infinityAction hs)) (specIsoRing t.overlapAction)
    (specIsoRing_square (affineToOverlapAlg n s).toRingHom _ _ t.overlapAction_affine)
    (specIsoRing_square (g).toRingHom _ _ fun z => (t.infinityAction_factor hs z).symm)

theorem properAction_affine : affineInclusion n s hs ≫ (t.properAction hs).hom =
    (specIsoRing t.a).hom ≫ affineInclusion n s hs := by
  change pushout.inl _ _ ≫ pushout.map (toAffine n s) (toInfinity n s hs)
    (toAffine n s) (toInfinity n s hs) (specIsoRing t.a).hom (specIsoRing (t.infinityAction hs)).hom
    (specIsoRing t.overlapAction).hom (specIsoRing_square _ _ _ t.overlapAction_affine)
    (specIsoRing_square (g).toRingHom _ _ fun z => (t.infinityAction_factor hs z).symm) = _
  rw [pushout.map,pushout.inl_desc]
  rfl

theorem properAction_infinity : infinityInclusion n s hs ≫ (t.properAction hs).hom =
    (specIsoRing (t.infinityAction hs)).hom ≫ infinityInclusion n s hs := by
  change pushout.inr _ _ ≫ pushout.map (toAffine n s) (toInfinity n s hs)
    (toAffine n s) (toInfinity n s hs) (specIsoRing t.a).hom (specIsoRing (t.infinityAction hs)).hom
    (specIsoRing t.overlapAction).hom (specIsoRing_square _ _ _ t.overlapAction_affine)
    (specIsoRing_square (g).toRingHom _ _ fun z => (t.infinityAction_factor hs z).symm) = _
  rw [pushout.map,pushout.inr_desc]
  rfl

theorem properAction_over : (t.properAction hs).hom ≫ gluedStructure n s hs =
    gluedStructure n s hs ≫ (specIsoRing t.σ).hom := by
  have hA : quadraticLocalCurveStructure n s =
      Spec.map (CommRingCat.ofHom (algebraMap K (QuadraticLocalCurveAlgebra n s))) := by
    change Spec.map (CommRingCat.ofHom (algebraMap K[X] (QuadraticLocalCurveAlgebra n s))) ≫
      Spec.map (CommRingCat.ofHom (C : K →+* K[X])) = _
    rw [← Spec.map_comp]
    rfl
  have hB : infinityStructure n s = Spec.map (CommRingCat.ofHom (algebraMap K B)) := by
    change Spec.map (CommRingCat.ofHom (algebraMap K[X] B)) ≫
      Spec.map (CommRingCat.ofHom (C : K →+* K[X])) = _
    rw [← Spec.map_comp]
    rfl
  apply pushout.hom_ext
  · change affineInclusion n s hs ≫ (_ ≫ _) = affineInclusion n s hs ≫ (_ ≫ _)
    rw [← Category.assoc,t.properAction_affine,Category.assoc,affineInclusion_structure,
      ← Category.assoc,affineInclusion_structure,hA]
    exact (specIsoRing_square _ _ _ t.constants).symm
  · change infinityInclusion n s hs ≫ (_ ≫ _) = infinityInclusion n s hs ≫ (_ ≫ _)
    rw [← Category.assoc,t.properAction_infinity,Category.assoc,infinityInclusion_structure,
      ← Category.assoc,infinityInclusion_structure,hB]
    exact (specIsoRing_square _ _ _ (t.infinityAction_constants hs)).symm
end AffineAction
end Ree.ProperSemilinear
