/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalCubicNativeChartUnitNorm
import Ree.OriginalProperCubicCharacterAction

/-! Original cubic deck automorphisms lie over the same finite-flat
cubic projection, rather than only over Spec K. Original chart
coefficient maps prove both local identities; true glued-curve descent
and proper-interface conjugation prove global. This gives the geometric
endomorphisms needed for the norm trace. -/
noncomputable section
namespace Ree.InfinityChart
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic Polynomial
variable {K : Type} [Field K] [CharP K 3]
variable (n : ℕ) (s : K) (hs : s ≠ 0)

theorem originalCubicAffineDeck_over_projection (c : ZMod 3) :
    (specIso (quadraticLocalCurveCubicAction n s (Multiplicative.ofAdd c))).hom ≫
      quadraticLocalCurveProjection n s = quadraticLocalCurveProjection n s := by
  have he : (quadraticLocalCurveCubicAction n s (Multiplicative.ofAdd c)).toRingHom.comp
      (algebraMap K[X] (QuadraticLocalCurveAlgebra n s)) =
        algebraMap K[X] (QuadraticLocalCurveAlgebra n s) := by
    apply RingHom.ext
    intro x
    exact (primeASDeckAction 3 (quadraticLocalCubicPhase n s) (Multiplicative.ofAdd c)).commutes x
  change Spec.map (CommRingCat.ofHom
      (quadraticLocalCurveCubicAction n s (Multiplicative.ofAdd c)).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap K[X] (QuadraticLocalCurveAlgebra n s))) = _
  rw [← Spec.map_comp]
  exact congrArg (fun f : K[X] →+* QuadraticLocalCurveAlgebra n s =>
    Spec.map (CommRingCat.ofHom f)) he

theorem originalCubicInfinityDeck_over_projection (c : ZMod 3) :
    (specIso (infinityCubicEquiv n s c)).hom ≫ projection n s = projection n s := by
  have he : (infinityCubicEquiv n s c).toRingHom.comp
      (algebraMap K[X] (CoordinateAlgebra n s)) =
        algebraMap K[X] (CoordinateAlgebra n s) := by
    apply RingHom.ext
    intro x
    exact (originalCubicInfinityBaseEquiv n s c).commutes x
  change Spec.map (CommRingCat.ofHom (infinityCubicEquiv n s c).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap K[X] (CoordinateAlgebra n s))) = _
  rw [← Spec.map_comp]
  exact congrArg (fun f : K[X] →+* CoordinateAlgebra n s =>
    Spec.map (CommRingCat.ofHom f)) he

theorem originalGlobalCubicDeck_over_cubicMap (c : ZMod 3) :
    (globalCubicIso n s hs c).hom ≫ cubicMap n s hs = cubicMap n s hs := by
  apply pushout.hom_ext
  · change affineInclusion n s hs ≫ (_ ≫ _) = affineInclusion n s hs ≫ _
    rw [← Category.assoc, globalCubicIso_affine, Category.assoc, affineInclusion_cubicMap,
      ← Category.assoc, originalCubicAffineDeck_over_projection]
  · change infinityInclusion n s hs ≫ (_ ≫ _) = infinityInclusion n s hs ≫ _
    rw [← Category.assoc, globalCubicIso_infinity, Category.assoc, infinityInclusion_cubicMap,
      ← Category.assoc, originalCubicInfinityDeck_over_projection]

theorem originalProperCubicDeckAut_over_normProjection (c : ZMod 3) :
    (originalProperCubicDeckAut n s hs c).hom ≫ originalProperCubicNormProjection n s hs =
      originalProperCubicNormProjection n s hs := by
  unfold originalProperCubicDeckAut originalProperCubicNormProjection
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
  exact congrArg (fun q => (eqToIso (properCubicScheme_eq n s hs)).hom ≫ q)
    (originalGlobalCubicDeck_over_cubicMap n s hs c)

end Ree.InfinityChart
