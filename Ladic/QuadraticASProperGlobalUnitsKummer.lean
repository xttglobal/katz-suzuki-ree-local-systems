/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.QuadraticASGaussianAffineUnits
import Ladic.QuadraticASProperCurve
import Ladic.OpenAffineChartConstants
import Ladic.KummerGlobalUnits
import Ladic.ProetaleH1NativePicardNaturality
import Ladic.AdditiveTorsionTower
import Mathlib.AlgebraicGeometry.Cover.Open

/- Proper Gaussian global units have all positive roots over geometric
algebraically closed constants. Chart localization proves density; affine
unit constants produce divisibility, which in turn proves a finite Kummer
H¹/Picard torsion equivalence without a root hypothesis. -/
noncomputable section
namespace Ladic.GaussianProper
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Ree.InfinityChart
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

private def affineCoordinateMap {A : Type} [CommRing A] {X : Scheme}
    (b : Spec (.of A) ⟶ X) : Γ(X, ⊤) →+* A :=
  (Scheme.ΓSpecIso (.of A)).hom.hom.comp b.appTop.hom

private theorem affineCoordinateMap_comp {A B : Type} [CommRing A] [CommRing B]
    {X : Scheme} (b : Spec (.of A) ⟶ X) (f : A →+* B) :
    affineCoordinateMap (Spec.map (CommRingCat.ofHom f) ≫ b) =
      f.comp (affineCoordinateMap b) := by
  change (((Spec.map (CommRingCat.ofHom f) ≫ b).appTop ≫
    (Scheme.ΓSpecIso (.of B)).hom).hom) = _
  rw [Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality]
  rfl

private theorem affineCoordinateMap_constant {A K : Type} [CommRing A] [CommRing K]
    {X : Scheme} (b : Spec (.of A) ⟶ X) (p : X ⟶ Spec (.of K)) (r : K →+* A)
    (h : b ≫ p = Spec.map (CommRingCat.ofHom r)) (c : K) :
    affineCoordinateMap b (schemeGlobalConstants p c) = r c := by
  change (((Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop ≫ b.appTop ≫
    (Scheme.ΓSpecIso (.of A)).hom) c) = _
  rw [← Scheme.Hom.comp_appTop_assoc, h, Scheme.ΓSpecIso_naturality]
  simp only [Iso.inv_hom_id_assoc]
  rfl

variable {K : Type} [Field K] [CharP K 3]

def globalAffineCoordinates : Γ(curve (K := K), ⊤) →+* AffineAlgebra K :=
  affineCoordinateMap affineInclusion
private def globalInfinityCoordinates : Γ(curve (K := K), ⊤) →+* InfinityAlgebra K :=
  affineCoordinateMap infinityInclusion

def globalConstants : K →+* Γ(curve (K := K), ⊤) := schemeGlobalConstants structureMap

private theorem infinityOverlapMap_injective : Function.Injective (infinityOverlapMap (K := K)) := by
  have hx : algebraMap K[X] (InfinityAlgebra K) X ∈ nonZeroDivisors (InfinityAlgebra K) := by
    apply mem_nonZeroDivisors_iff_left.mpr
    intro z hz
    rw [← Algebra.smul_def] at hz
    exact (smul_eq_zero_iff_right (X_ne_zero : (X : K[X]) ≠ 0)).mp hz
  have hm : Submonoid.powers (algebraMap K[X] (InfinityAlgebra K) X) ≤
      nonZeroDivisors (InfinityAlgebra K) := by
    rintro x ⟨n, rfl⟩
    exact pow_mem hx n
  exact IsLocalization.injective (OverlapAlgebra K) hm

private theorem globalCoordinates_overlap : (affineOverlapMap (K := K)).comp globalAffineCoordinates =
    (infinityOverlapMap (K := K)).comp globalInfinityCoordinates := by
  rw [globalAffineCoordinates, globalInfinityCoordinates, ← affineCoordinateMap_comp,
    ← affineCoordinateMap_comp]
  exact congrArg affineCoordinateMap (pushout.condition
    (f := toAffine (K := K)) (g := toInfinity (K := K)))

private def chartCover : (curve (K := K)).OpenCover where
  I₀ := Bool
  X b := match b with | false => affine (K := K) | true => infinity (K := K)
  f b := match b with
    | false => affineInclusion (K := K)
    | true => infinityInclusion (K := K)
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    constructor
    · intro z
      rcases curve_covered z with ⟨x, hx⟩ | ⟨x, hx⟩
      · exact ⟨false, x, hx⟩
      · exact ⟨true, x, hx⟩
    · intro b
      cases b <;> infer_instance

theorem globalAffineCoordinates_injective : Function.Injective (globalAffineCoordinates (K := K)) := by
  intro x y h
  have hi : globalInfinityCoordinates x = globalInfinityCoordinates y := by
    apply infinityOverlapMap_injective
    exact (RingHom.congr_fun globalCoordinates_overlap x).symm.trans
      ((congrArg (affineOverlapMap (K := K)) h).trans (RingHom.congr_fun globalCoordinates_overlap y))
  apply Scheme.OpenCover.ext_elem x y (chartCover (K := K))
  intro b
  cases b
  · apply (Scheme.ΓSpecIso (.of (AffineAlgebra K))).commRingCatIsoToRingEquiv.injective
    exact h
  · apply (Scheme.ΓSpecIso (.of (InfinityAlgebra K))).commRingCatIsoToRingEquiv.injective
    exact hi

private theorem affineInclusion_structure : affineInclusion (K := K) ≫ structureMap =
    Spec.map (CommRingCat.ofHom ((algebraMap K[X] (AffineAlgebra K)).comp C)) := by
  unfold structureMap
  rw [← Category.assoc, affineInclusion_projection, Category.assoc, RationalBase.affine_structure]
  unfold affineProjection RationalBase.constants
  rw [← Spec.map_comp]
  rfl

@[simp] theorem globalConstants_affine (c : K) : globalAffineCoordinates (globalConstants c) =
    (algebraMap K[X] (AffineAlgebra K)) (C c) :=
  affineCoordinateMap_constant affineInclusion structureMap _ affineInclusion_structure c

theorem gaussianProperGlobalUnits_roots [IsAlgClosed K] (m : ℕ) (hm : 0 < m)
    (u : Γ(curve (K := K), ⊤)ˣ) : ∃ v : Γ(curve (K := K), ⊤)ˣ, v ^ m = u := by
  obtain ⟨c, hc⟩ := gaussianAffineUnit_constant
    (Units.map (globalAffineCoordinates (K := K)).toMonoidHom u)
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (c : K) hm
  have hd0 : d ≠ 0 := by
    intro h0
    rw [h0, zero_pow (Nat.ne_of_gt hm)] at hd
    exact c.ne_zero hd.symm
  let v := Units.map (globalConstants (K := K)).toMonoidHom (Units.mk0 d hd0)
  refine ⟨v, Units.ext ?_⟩
  apply globalAffineCoordinates_injective
  change globalAffineCoordinates ((globalConstants d) ^ m) = globalAffineCoordinates u.val
  rw [map_pow, globalConstants_affine, ← map_pow, ← map_pow, hd]
  exact hc.symm

private theorem globalInteger_unit (m : ℕ) (hm : IsUnit (m : K)) :
    IsUnit (m : Γ(curve (K := K), ⊤)) := by
  simpa only [map_natCast] using hm.map (globalConstants (K := K))

def nativeKummerPicardMap (m : ℕ) :
    Sheaf.H.{1,1} (largeProetaleRootsOfUnity (curve (K := K)) m) 1 →+
      NativeGeometricPicard (curve (K := K)) :=
  (proetaleHOneGeometricPicardAddEquiv (curve (K := K))).toAddMonoidHom.comp
    (Sheaf.H.map.{1,1} (kernel.ι (largeProetaleMultiplicativePower (curve (K := K)) m)) 1)

private theorem nativeKummerPicardMap_image (m : ℕ) (hm : 0 < m) (hu : IsUnit (m : K))
    (x : NativeGeometricPicard (curve (K := K))) :
    (∃ y, nativeKummerPicardMap m y = x) ↔ m • x = 0 := by
  let E := proetaleHOneGeometricPicardAddEquiv (curve (K := K))
  have hi := proetaleKummerHOne_mem_image_iff (curve (K := K)) m hm (globalInteger_unit m hu) (E.symm x)
  constructor
  · rintro ⟨y, hy⟩
    have hy' : Sheaf.H.map.{1,1}
        (kernel.ι (largeProetaleMultiplicativePower (curve (K := K)) m)) 1 y = E.symm x := by
      apply E.injective
      exact hy.trans (E.apply_symm_apply x).symm
    have hz := congrArg E (hi.mp ⟨y, hy'⟩)
    simpa only [map_nsmul, map_zero, E.apply_symm_apply] using hz
  · intro hx
    have hx' : m • E.symm x = 0 := by simpa only [map_nsmul, map_zero] using congrArg E.symm hx
    obtain ⟨y, hy⟩ := hi.mpr hx'
    exact ⟨y, (congrArg E hy).trans (E.apply_symm_apply x)⟩

def nativeKummerPicardTorsionEquiv [IsAlgClosed K] (m : ℕ) (hm : 0 < m) (hu : IsUnit (m : K)) :
    Sheaf.H.{1,1} (largeProetaleRootsOfUnity (curve (K := K)) m) 1 ≃+
      additiveTorsionSubgroup (NativeGeometricPicard (curve (K := K))) m :=
  additiveTorsionImageEquiv m (nativeKummerPicardMap m)
    ((proetaleHOneGeometricPicardAddEquiv (curve (K := K))).injective.comp
      (proetaleKummerHOne_injective_of_global_roots (curve (K := K)) m hm (globalInteger_unit m hu)
        (gaussianProperGlobalUnits_roots m hm)))
    (nativeKummerPicardMap_image m hm hu)

end Ladic.GaussianProper
