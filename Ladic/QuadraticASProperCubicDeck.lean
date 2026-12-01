/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.QuadraticASProperSpecialFiberOpen
import Ladic.QuadraticASCurveDeckReflection
import Mathlib.AlgebraicGeometry.Cover.Open
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.Tactic

/- Cubic translations on the same proper Gaussian completion. The infinity
chart is refined by D(1+c*t) and D(t); the first chart carries the fractional
linear formula and the second uses the reciprocal affine chart.
Scheme-theoretic density, controls uniqueness of the extension and its action
laws. -/
noncomputable section
namespace Ladic.GaussianProper
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

private theorem separated_ext_of_ker_zero {W X Y : Scheme}
    [Y.IsSeparated] (j : W ⟶ X) (hj : j.ker = ⊥)
    (f g : X ⟶ Y) (h : j ≫ f = j ≫ g) : f = g := by
  have hk : (equalizer.ι f g).ker = ⊥ := by
    apply le_antisymm ?_ bot_le
    have hl := (equalizer.lift j h).le_ker_comp (equalizer.ι f g)
    simpa only [equalizer.lift_ι, hj] using hl
  letI : IsIso (equalizer.ι f g) := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr hk
  rw [← cancel_epi (equalizer.ι f g)]
  exact equalizer.condition f g

private theorem conjugatedAction_commutes {A B : Type} [CommRing A] [CommRing B]
    (e : A ≃+* B) (d s : A ≃+* A) (r : B ≃+* B)
    (hs : e.toRingHom.comp s.toRingHom = r.toRingHom.comp e.toRingHom)
    (hd : Function.Commute d s) :
    (e.symm.trans (d.trans e)).toRingHom.comp r.toRingHom =
      r.toRingHom.comp (e.symm.trans (d.trans e)).toRingHom := by
  apply RingHom.ext
  intro x
  obtain ⟨y, rfl⟩ := e.surjective x
  have hy := RingHom.congr_fun hs y
  have hz := RingHom.congr_fun hs (d y)
  change e (s y) = r (e y) at hy
  change e (s (d y)) = r (e (d y)) at hz
  change e (d (e.symm (r (e y)))) = r (e (d (e.symm (e y))))
  rw [← hy, e.symm_apply_apply, e.symm_apply_apply, ← hz]
  exact congrArg e (hd y)

private theorem fractionalCubicSquare {B : Type} [CommRing B]
    (t z c : B) (u : Bˣ) (hu : (u : B) = 1 + c * t)
    (h3 : (3 : B) = 0) (hc : c ^ 3 = c) (hz : z ^ 2 = t - t ^ 3) :
    ((↑u⁻¹ : B) ^ 2 * z) ^ 2 =
      t * (↑u⁻¹ : B) - (t * (↑u⁻¹ : B)) ^ 3 := by
  have hcube : (u : B) ^ 3 = 1 + c * t ^ 3 := by
    rw [hu]
    linear_combination t ^ 3 * hc + (c * t + c ^ 2 * t ^ 2) * h3
  have hd : (t * (u : B) ^ 2 - t ^ 3) * (u : B) = t - t ^ 3 := by
    calc
      _ = t * (u : B) ^ 3 - t ^ 3 * (u : B) := by ring
      _ = t - t ^ 3 := by rw [hcube, hu]; ring
  calc
    _ = (↑u⁻¹ : B) ^ 4 * (t - t ^ 3) := by rw [mul_pow, hz]; ring
    _ = (↑u⁻¹ : B) ^ 4 * ((t * (u : B) ^ 2 - t ^ 3) * (u : B)) := by rw [hd]
    _ = t * (↑u⁻¹ : B) * (((u : B) * ↑u⁻¹) ^ 3) -
      (t * (↑u⁻¹ : B)) ^ 3 * ((u : B) * ↑u⁻¹) := by ring
    _ = _ := by simp

private theorem specMap_comp_ring {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) :
    Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) =
      Spec.map (CommRingCat.ofHom (g.comp f)) := by
  rw [← Spec.map_comp]
  rfl

private theorem pullback_gluing {A B C D Y : Scheme} (i : A ⟶ B) (j : C ⟶ B)
    (p : D ⟶ A) (q : D ⟶ C) (H : IsPullback p q i j)
    (f : A ⟶ Y) (g : C ⟶ Y) (h : p ≫ f = q ≫ g) :
    pullback.fst i j ≫ f = pullback.snd i j ≫ g := by
  apply (cancel_epi H.isoPullback.hom).mp
  simpa only [← Category.assoc, H.isoPullback_hom_fst,
    H.isoPullback_hom_snd] using h

private theorem pullback_gluing_swap {A B C Y : Scheme} (i : A ⟶ B) (j : C ⟶ B)
    (f : A ⟶ Y) (g : C ⟶ Y)
    (h : pullback.fst i j ≫ f = pullback.snd i j ≫ g) :
    pullback.fst j i ≫ g = pullback.snd j i ≫ f := by
  apply (cancel_epi (pullbackSymmetry i j).hom).mp
  simpa only [← Category.assoc, pullbackSymmetry_hom_comp_fst,
    pullbackSymmetry_hom_comp_snd] using h.symm

private theorem pushout_ext_of_right_dense {W A B Y : Scheme}
    (i : W ⟶ A) (j : W ⟶ B) [HasPushout i j] [Y.IsSeparated] (hj : j.ker = ⊥)
    (f g : pushout i j ⟶ Y) (h : pushout.inl i j ≫ f = pushout.inl i j ≫ g) :
    f = g := by
  apply pushout.hom_ext h
  apply separated_ext_of_ker_zero j hj
  calc
    _ = (i ≫ pushout.inl i j) ≫ f := by rw [← Category.assoc, ← pushout.condition]
    _ = i ≫ (pushout.inl i j ≫ f) := Category.assoc _ _ _
    _ = i ≫ (pushout.inl i j ≫ g) := congrArg (fun z => i ≫ z) h
    _ = _ := by rw [← Category.assoc, pushout.condition, Category.assoc]

private def cubicKummerMap {A B : Type} [CommRing A] [CommRing B]
    [Nontrivial A] (f : A →+* B) (a : A) (z : B) (hz : z ^ 2 = f a) :
    QuadraticKummerAlgebra a →+* B :=
  AdjoinRoot.lift f z (by rw [quadraticKummerPolynomial_eval₂]; exact sub_eq_zero.mpr hz)

private theorem cubicKummerMap_coefficient {A B : Type} [CommRing A] [CommRing B]
    [Nontrivial A] (f : A →+* B) (a : A) (z : B) (hz : z ^ 2 = f a) (p : A) :
    cubicKummerMap f a z hz (algebraMap A (QuadraticKummerAlgebra a) p) = f p :=
  AdjoinRoot.lift_of _
private theorem cubicKummerMap_root {A B : Type} [CommRing A] [CommRing B]
    [Nontrivial A] (f : A →+* B) (a : A) (z : B) (hz : z ^ 2 = f a) :
    cubicKummerMap f a z hz (quadraticKummerGenerator a) = z := AdjoinRoot.lift_root _

variable {K : Type} [Field K] [CharP K 3]
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private theorem affineCubicPolynomial_shift (d : Multiplicative (ZMod 3)) :
    (quadraticKummerPolynomial (X ^ 3 - X : K[X])).map
      (Polynomial.algEquivAevalXAddC (primeASConstant 3 (A := K) d.toAdd)) =
        quadraticKummerPolynomial (X ^ 3 - X : K[X]) := by
  simp only [quadraticKummerPolynomial, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  change X ^ 2 - C ((X ^ 3 - X : K[X]).comp
    (X + C (primeASConstant 3 (A := K) d.toAdd))) = _
  rw [sub_comp, pow_comp, X_comp, add_pow_char, ← C_pow, primeASConstant_pow]
  congr 1
  ring

def affineCubicDeckRing (d : Multiplicative (ZMod 3)) : AffineAlgebra K ≃ₐ[K] AffineAlgebra K :=
  AdjoinRoot.mapAlgEquiv
    (Polynomial.algEquivAevalXAddC (primeASConstant 3 (A := K) d.toAdd))
    (quadraticKummerPolynomial (X ^ 3 - X : K[X]))
    (quadraticKummerPolynomial (X ^ 3 - X : K[X]))
    (by simpa only [affineCubicPolynomial_shift] using
      Associated.refl (quadraticKummerPolynomial (X ^ 3 - X : K[X])))

private theorem affineCubicDeckRing_base (d : Multiplicative (ZMod 3)) (p : K[X]) :
    affineCubicDeckRing (K := K) d (algebraMap K[X] (AffineAlgebra K) p) =
      algebraMap K[X] (AffineAlgebra K) (p.comp (X + C (primeASConstant 3 d.toAdd))) := by
  simp only [affineCubicDeckRing, AdjoinRoot.algebraMap_eq,
    AdjoinRoot.coe_mapAlgEquiv, AdjoinRoot.map_of]
  rfl

private theorem affineCubicDeckRing_coefficient (d : Multiplicative (ZMod 3)) :
    affineCubicDeckRing d (algebraMap K[X] (AffineAlgebra K) X) =
      algebraMap K[X] (AffineAlgebra K) X +
        algebraMap K (AffineAlgebra K) (primeASConstant 3 d.toAdd) := by
  rw [affineCubicDeckRing_base, X_comp, map_add]
  rfl

private theorem affineCubicDeckRing_root (d : Multiplicative (ZMod 3)) :
    affineCubicDeckRing d (quadraticKummerGenerator (X ^ 3 - X : K[X])) =
      quadraticKummerGenerator (X ^ 3 - X : K[X]) := by
  simp only [affineCubicDeckRing, quadraticKummerGenerator,
    AdjoinRoot.coe_mapAlgEquiv, AdjoinRoot.map_root]

def cubicInfinityDenominator (d : Multiplicative (ZMod 3)) : InfinityAlgebra K :=
  1 + algebraMap K (InfinityAlgebra K) (primeASConstant 3 d.toAdd) *
    algebraMap K[X] (InfinityAlgebra K) X

abbrev CubicInfinityChart (K : Type) [Field K] [CharP K 3]
    (d : Multiplicative (ZMod 3)) := Localization.Away (cubicInfinityDenominator (K := K) d)

private def cubicInfinityDenominatorUnit (d : Multiplicative (ZMod 3)) : (CubicInfinityChart K d)ˣ where
  val := algebraMap (InfinityAlgebra K) (CubicInfinityChart K d) (cubicInfinityDenominator d)
  inv := IsLocalization.Away.invSelf (cubicInfinityDenominator (K := K) d)
  val_inv := IsLocalization.Away.mul_invSelf _
  inv_val := by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf _

private def cubicInfinityScalar (d : Multiplicative (ZMod 3)) : K →+* CubicInfinityChart K d :=
  (algebraMap (InfinityAlgebra K) (CubicInfinityChart K d)).comp
    ((algebraMap K[X] (InfinityAlgebra K)).comp C)

private def cubicInfinityCoordinate (d : Multiplicative (ZMod 3)) : CubicInfinityChart K d :=
  algebraMap (InfinityAlgebra K) (CubicInfinityChart K d)
    (algebraMap K[X] (InfinityAlgebra K) X)

private def cubicInfinityRoot (d : Multiplicative (ZMod 3)) : CubicInfinityChart K d :=
  algebraMap (InfinityAlgebra K) (CubicInfinityChart K d)
    (quadraticKummerGenerator (X - X ^ 3 : K[X]))

private theorem cubicInfinityRoot_square (d : Multiplicative (ZMod 3)) :
    cubicInfinityRoot (K := K) d ^ 2 = cubicInfinityCoordinate (K := K) d - cubicInfinityCoordinate (K := K) d ^ 3 := by
  unfold cubicInfinityRoot cubicInfinityCoordinate
  rw [← map_pow, quadraticKummerGenerator_equation, map_sub, map_pow, map_sub, map_pow]

private theorem cubicInfinitySquare (d : Multiplicative (ZMod 3)) :
    ((↑(cubicInfinityDenominatorUnit (K := K) d)⁻¹ : CubicInfinityChart K d) ^ 2 *
      cubicInfinityRoot d) ^ 2 =
    (eval₂RingHom (cubicInfinityScalar d)
      (cubicInfinityCoordinate (K := K) d * (↑(cubicInfinityDenominatorUnit (K := K) d)⁻¹ : CubicInfinityChart K d)))
        (X - X ^ 3 : K[X]) := by
  simp only [Polynomial.coe_eval₂RingHom, eval₂_sub, eval₂_pow, eval₂_X]
  change ((↑(cubicInfinityDenominatorUnit (K := K) d)⁻¹ : CubicInfinityChart K d) ^ 2 *
      cubicInfinityRoot (K := K) d) ^ 2 =
    cubicInfinityCoordinate (K := K) d * (↑(cubicInfinityDenominatorUnit (K := K) d)⁻¹ : CubicInfinityChart K d) -
      (cubicInfinityCoordinate (K := K) d * (↑(cubicInfinityDenominatorUnit (K := K) d)⁻¹ : CubicInfinityChart K d)) ^ 3
  apply fractionalCubicSquare (c := cubicInfinityScalar d (primeASConstant 3 d.toAdd))
  · change algebraMap (InfinityAlgebra K) (CubicInfinityChart K d)
      (1 + algebraMap K (InfinityAlgebra K) (primeASConstant 3 d.toAdd) *
        algebraMap K[X] (InfinityAlgebra K) X) = _
    simp only [map_add, map_one, map_mul]
    rfl
  · have h := congrArg (cubicInfinityScalar (K := K) d) (CharP.cast_eq_zero K 3)
    simpa only [Nat.cast_ofNat, map_ofNat, map_zero] using h
  · exact (map_pow (cubicInfinityScalar (K := K) d) _ 3).symm.trans
      (congrArg (cubicInfinityScalar (K := K) d) (primeASConstant_pow 3 d.toAdd))
  · exact cubicInfinityRoot_square d

def cubicInfinityRingMap (d : Multiplicative (ZMod 3)) : InfinityAlgebra K →+* CubicInfinityChart K d :=
  cubicKummerMap
    (eval₂RingHom (cubicInfinityScalar d)
      (cubicInfinityCoordinate (K := K) d * (↑(cubicInfinityDenominatorUnit (K := K) d)⁻¹ : CubicInfinityChart K d)))
    (X - X ^ 3 : K[X])
    ((↑(cubicInfinityDenominatorUnit (K := K) d)⁻¹ : CubicInfinityChart K d) ^ 2 *
      cubicInfinityRoot d) (cubicInfinitySquare d)

private def cubicInfinityCoverElements (d : Multiplicative (ZMod 3)) : Bool → InfinityAlgebra K
  | false => cubicInfinityDenominator d
  | true => algebraMap K[X] (InfinityAlgebra K) X

private theorem cubicInfinityCover_span (d : Multiplicative (ZMod 3)) :
    Ideal.span (Set.range (cubicInfinityCoverElements (K := K) d)) = ⊤ := by
  apply top_unique
  rw [← Ideal.span_singleton_one]
  apply Ideal.span_le.mpr
  rintro x rfl
  have hd := Ideal.subset_span (Set.mem_range_self false :
    cubicInfinityDenominator d ∈ Set.range (cubicInfinityCoverElements (K := K) d))
  have ht := Ideal.subset_span (Set.mem_range_self true :
    algebraMap K[X] (InfinityAlgebra K) X ∈ Set.range (cubicInfinityCoverElements (K := K) d))
  have hm := Ideal.mul_mem_left _ (algebraMap K (InfinityAlgebra K) (primeASConstant 3 d.toAdd)) ht
  change (1 : InfinityAlgebra K) ∈ Ideal.span (Set.range (cubicInfinityCoverElements (K := K) d))
  simpa only [cubicInfinityCoverElements, cubicInfinityDenominator, add_sub_cancel_right] using Ideal.sub_mem _ hd hm

def cubicInfinityCover (d : Multiplicative (ZMod 3)) : (infinity (K := K)).AffineOpenCover :=
  Scheme.affineOpenCoverOfSpanRangeEqTop (cubicInfinityCoverElements d) (cubicInfinityCover_span d)

private theorem cubicInfinityRingMap_coordinate (d : Multiplicative (ZMod 3)) :
    cubicInfinityRingMap d (algebraMap K[X] (InfinityAlgebra K) X) =
      cubicInfinityCoordinate d * (↑(cubicInfinityDenominatorUnit (K := K) d)⁻¹ : CubicInfinityChart K d) := by
  rw [cubicInfinityRingMap, cubicKummerMap_coefficient]
  exact eval₂_X _ _

private theorem cubicInfinityRingMap_root (d : Multiplicative (ZMod 3)) :
    cubicInfinityRingMap d (quadraticKummerGenerator (X - X ^ 3 : K[X])) =
      (↑(cubicInfinityDenominatorUnit (K := K) d)⁻¹ : CubicInfinityChart K d) ^ 2 *
        cubicInfinityRoot d := by
  unfold cubicInfinityRingMap
  exact cubicKummerMap_root _ _ _ _

private def jointCoordinateUnit {B : Type} [CommRing B]
    (g : OverlapAlgebra K →+* B) : Bˣ :=
  Units.map g.toMonoidHom (GaussianReciprocal.infinityCoordinateUnit (K := K))

private def jointDenominatorUnit {B : Type} [CommRing B]
    (d : Multiplicative (ZMod 3)) (f : CubicInfinityChart K d →+* B) : Bˣ :=
  Units.map f.toMonoidHom (cubicInfinityDenominatorUnit (K := K) d)

private theorem jointCoordinate {B : Type} [CommRing B]
    (d : Multiplicative (ZMod 3)) (f : CubicInfinityChart K d →+* B)
    (g : OverlapAlgebra K →+* B)
    (h : f.comp (algebraMap (InfinityAlgebra K) (CubicInfinityChart K d)) =
      g.comp (infinityOverlapMap (K := K))) :
    f (cubicInfinityCoordinate d) = (jointCoordinateUnit g : B) :=
  RingHom.congr_fun h (algebraMap K[X] (InfinityAlgebra K) X)

private theorem jointDenominator {B : Type} [CommRing B]
    (d : Multiplicative (ZMod 3)) (f : CubicInfinityChart K d →+* B)
    (g : OverlapAlgebra K →+* B)
    (h : f.comp (algebraMap (InfinityAlgebra K) (CubicInfinityChart K d)) =
      g.comp (infinityOverlapMap (K := K))) :
    (jointDenominatorUnit d f : B) =
      1 + g ((GaussianReciprocal.infinityScalar (K := K)) (primeASConstant 3 d.toAdd)) *
        (jointCoordinateUnit g : B) := by
  have he := RingHom.congr_fun h (cubicInfinityDenominator d)
  simp only [RingHom.comp_apply] at he
  change f (algebraMap (InfinityAlgebra K) (CubicInfinityChart K d)
    (cubicInfinityDenominator d)) = _
  rw [he]
  simp only [cubicInfinityDenominator, map_add, map_one, map_mul]
  rfl

private theorem jointInfinityCoordinate_unit {B : Type} [CommRing B]
    (d : Multiplicative (ZMod 3)) (f : CubicInfinityChart K d →+* B)
    (g : OverlapAlgebra K →+* B)
    (h : f.comp (algebraMap (InfinityAlgebra K) (CubicInfinityChart K d)) =
      g.comp (infinityOverlapMap (K := K))) :
    IsUnit ((f.comp (cubicInfinityRingMap d)) (algebraMap K[X] (InfinityAlgebra K) X)) := by
  have he : (f.comp (cubicInfinityRingMap d)) (algebraMap K[X] (InfinityAlgebra K) X) =
      ((jointCoordinateUnit g * (jointDenominatorUnit d f)⁻¹ : Bˣ) : B) := by
    rw [RingHom.comp_apply, cubicInfinityRingMap_coordinate, map_mul, jointCoordinate d f g h]
    rfl
  rw [he]
  exact Units.isUnit _

private def jointInfinityToOverlap {B : Type} [CommRing B]
    (d : Multiplicative (ZMod 3)) (f : CubicInfinityChart K d →+* B)
    (g : OverlapAlgebra K →+* B)
    (h : f.comp (algebraMap (InfinityAlgebra K) (CubicInfinityChart K d)) =
      g.comp (infinityOverlapMap (K := K))) : OverlapAlgebra K →+* B :=
  IsLocalization.Away.lift (algebraMap K[X] (InfinityAlgebra K) X)
    (g := f.comp (cubicInfinityRingMap d)) (jointInfinityCoordinate_unit d f g h)

private theorem jointInfinityToOverlap_coefficient {B : Type} [CommRing B]
    (d : Multiplicative (ZMod 3)) (f : CubicInfinityChart K d →+* B)
    (g : OverlapAlgebra K →+* B)
    (h : f.comp (algebraMap (InfinityAlgebra K) (CubicInfinityChart K d)) =
      g.comp (infinityOverlapMap (K := K))) (x : InfinityAlgebra K) :
    jointInfinityToOverlap d f g h (infinityOverlapMap x) = f (cubicInfinityRingMap d x) :=
  IsLocalization.Away.lift_eq _ _ _

private theorem jointInfinityToOverlap_unit {B : Type} [CommRing B]
    (d : Multiplicative (ZMod 3)) (f : CubicInfinityChart K d →+* B)
    (g : OverlapAlgebra K →+* B)
    (h : f.comp (algebraMap (InfinityAlgebra K) (CubicInfinityChart K d)) =
      g.comp (infinityOverlapMap (K := K))) :
    Units.map (jointInfinityToOverlap d f g h).toMonoidHom
      (GaussianReciprocal.infinityCoordinateUnit (K := K)) =
        jointCoordinateUnit g * (jointDenominatorUnit d f)⁻¹ := by
  apply Units.ext
  change jointInfinityToOverlap d f g h
    (infinityOverlapMap (algebraMap K[X] (InfinityAlgebra K) X)) = _
  rw [jointInfinityToOverlap_coefficient, cubicInfinityRingMap_coordinate, map_mul,
    jointCoordinate d f g h]
  rfl

private theorem jointInfinityToOverlap_inverse {B : Type} [CommRing B]
    (d : Multiplicative (ZMod 3)) (f : CubicInfinityChart K d →+* B)
    (g : OverlapAlgebra K →+* B)
    (h : f.comp (algebraMap (InfinityAlgebra K) (CubicInfinityChart K d)) =
      g.comp (infinityOverlapMap (K := K))) :
    jointInfinityToOverlap d f g h (↑(GaussianReciprocal.infinityCoordinateUnit (K := K))⁻¹ : OverlapAlgebra K) =
      (↑(jointDenominatorUnit d f) : B) * ↑(jointCoordinateUnit g)⁻¹ := by
  have he := congrArg (fun u : Bˣ => (↑u⁻¹ : B)) (jointInfinityToOverlap_unit d f g h)
  change (jointInfinityToOverlap d f g h).toMonoidHom
      (↑(GaussianReciprocal.infinityCoordinateUnit (K := K))⁻¹ : OverlapAlgebra K) = _
  simpa only [Units.coe_map_inv, mul_inv_rev, inv_inv, Units.val_mul] using he

private theorem jointInfinityToOverlap_root {B : Type} [CommRing B]
    (d : Multiplicative (ZMod 3)) (f : CubicInfinityChart K d →+* B)
    (g : OverlapAlgebra K →+* B)
    (h : f.comp (algebraMap (InfinityAlgebra K) (CubicInfinityChart K d)) =
      g.comp (infinityOverlapMap (K := K))) :
    jointInfinityToOverlap d f g h (GaussianReciprocal.infinityRoot (K := K)) =
      (↑(jointDenominatorUnit d f)⁻¹ : B) ^ 2 * g (GaussianReciprocal.infinityRoot (K := K)) := by
  change jointInfinityToOverlap d f g h
    (infinityOverlapMap (quadraticKummerGenerator (X - X ^ 3 : K[X]))) = _
  rw [jointInfinityToOverlap_coefficient, cubicInfinityRingMap_root, map_mul, map_pow]
  have he := RingHom.congr_fun h (quadraticKummerGenerator (X - X ^ 3 : K[X]))
  rw [show f (cubicInfinityRoot d) = g (GaussianReciprocal.infinityRoot (K := K)) from he]
  rfl

private theorem jointInfinityToOverlap_scalar {B : Type} [CommRing B]
    (d : Multiplicative (ZMod 3)) (f : CubicInfinityChart K d →+* B)
    (g : OverlapAlgebra K →+* B)
    (h : f.comp (algebraMap (InfinityAlgebra K) (CubicInfinityChart K d)) =
      g.comp (infinityOverlapMap (K := K))) (c : K) :
    jointInfinityToOverlap d f g h ((GaussianReciprocal.infinityScalar (K := K)) c) =
      g ((GaussianReciprocal.infinityScalar (K := K)) c) := by
  change jointInfinityToOverlap d f g h
    (infinityOverlapMap (algebraMap K[X] (InfinityAlgebra K) (C c))) = _
  rw [jointInfinityToOverlap_coefficient, cubicInfinityRingMap, cubicKummerMap_coefficient,
    Polynomial.coe_eval₂RingHom, eval₂_C]
  exact RingHom.congr_fun h (algebraMap K[X] (InfinityAlgebra K) (C c))

private theorem affineCubicDeckRing_constant (d : Multiplicative (ZMod 3)) (c : K) :
    affineCubicDeckRing d (algebraMap K[X] (AffineAlgebra K) (C c)) =
      algebraMap K[X] (AffineAlgebra K) (C c) := by
  change affineCubicDeckRing d (algebraMap K (AffineAlgebra K) c) = _
  exact AlgEquiv.commutes _ c

private theorem jointInfinityToOverlap_affine {B : Type} [CommRing B]
    (d : Multiplicative (ZMod 3)) (f : CubicInfinityChart K d →+* B)
    (g : OverlapAlgebra K →+* B)
    (h : f.comp (algebraMap (InfinityAlgebra K) (CubicInfinityChart K d)) =
      g.comp (infinityOverlapMap (K := K))) :
    (jointInfinityToOverlap d f g h).comp (affineOverlapMap (K := K)) =
      (g.comp (affineOverlapMap (K := K))).comp (affineCubicDeckRing d).toRingHom := by
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro c
      change jointInfinityToOverlap d f g h (affineOverlapMap
          (algebraMap K[X] (AffineAlgebra K) (C c))) =
        g (affineOverlapMap (affineCubicDeckRing d
          (algebraMap K[X] (AffineAlgebra K) (C c))))
      rw [affineCubicDeckRing_constant]
      simp only [affineOverlapMap, GaussianReciprocal.affineOverlapMap_coefficient, eval₂_C]
      exact jointInfinityToOverlap_scalar d f g h c
    · change jointInfinityToOverlap d f g h (affineOverlapMap
          (algebraMap K[X] (AffineAlgebra K) X)) =
        g (affineOverlapMap (affineCubicDeckRing d
          (algebraMap K[X] (AffineAlgebra K) X)))
      rw [affineCubicDeckRing_coefficient, map_add, map_add]
      simp only [affineOverlapMap, GaussianReciprocal.affineOverlapMap_coefficient, eval₂_X]
      rw [jointInfinityToOverlap_inverse, jointDenominator d f g h]
      have hc : GaussianReciprocal.affineOverlapMap (K := K)
          (algebraMap K (AffineAlgebra K) (primeASConstant 3 d.toAdd)) =
        (GaussianReciprocal.infinityScalar (K := K)) (primeASConstant 3 d.toAdd) := by
        change GaussianReciprocal.affineOverlapMap (K := K)
          (algebraMap K[X] (AffineAlgebra K) (C (primeASConstant 3 d.toAdd))) = _
        rw [GaussianReciprocal.affineOverlapMap_coefficient, eval₂_C]
      rw [hc]
      change (1 + g ((GaussianReciprocal.infinityScalar (K := K)) (primeASConstant 3 d.toAdd)) *
        ↑(jointCoordinateUnit g)) * ↑(jointCoordinateUnit g)⁻¹ =
          g (↑(GaussianReciprocal.infinityCoordinateUnit (K := K))⁻¹ : OverlapAlgebra K) +
            g ((GaussianReciprocal.infinityScalar (K := K)) (primeASConstant 3 d.toAdd))
      rw [show g (↑(GaussianReciprocal.infinityCoordinateUnit (K := K))⁻¹ : OverlapAlgebra K) =
        (↑(jointCoordinateUnit g)⁻¹ : B) from rfl]
      change (1 + g ((GaussianReciprocal.infinityScalar (K := K)) (primeASConstant 3 d.toAdd)) *
        ↑(jointCoordinateUnit g)) * ↑(jointCoordinateUnit g)⁻¹ =
          ↑(jointCoordinateUnit g)⁻¹ +
            g ((GaussianReciprocal.infinityScalar (K := K)) (primeASConstant 3 d.toAdd))
      rw [add_mul, one_mul, mul_assoc, Units.mul_inv, mul_one]
  · change jointInfinityToOverlap d f g h (affineOverlapMap
        (quadraticKummerGenerator (X ^ 3 - X : K[X]))) =
      g (affineOverlapMap (affineCubicDeckRing d
        (quadraticKummerGenerator (X ^ 3 - X : K[X]))))
    rw [affineCubicDeckRing_root]
    simp only [affineOverlapMap, GaussianReciprocal.affineOverlapMap_root]
    rw [map_mul, map_pow, jointInfinityToOverlap_inverse, jointInfinityToOverlap_root,
      map_mul, map_pow]
    rw [show g (↑(GaussianReciprocal.infinityCoordinateUnit (K := K))⁻¹ : OverlapAlgebra K) =
      (↑(jointCoordinateUnit g)⁻¹ : B) from rfl]
    change (↑(jointDenominatorUnit d f) * ↑(jointCoordinateUnit g)⁻¹ : B) ^ 2 *
      ((↑(jointDenominatorUnit d f)⁻¹ : B) ^ 2 *
        g (GaussianReciprocal.infinityRoot (K := K))) =
      (↑(jointCoordinateUnit g)⁻¹ : B) ^ 2 * g (GaussianReciprocal.infinityRoot (K := K))
    calc
      _ = (↑(jointCoordinateUnit g)⁻¹ : B) ^ 2 *
        ((↑(jointDenominatorUnit d f) : B) * ↑(jointDenominatorUnit d f)⁻¹) ^ 2 *
        g (GaussianReciprocal.infinityRoot (K := K)) := by ring
      _ = _ := by simp

private def cubicInfinityLocalization (d : Multiplicative (ZMod 3)) : InfinityAlgebra K →+* CubicInfinityChart K d :=
  algebraMap _ _
private def cubicInfinityInclusion (d : Multiplicative (ZMod 3)) :
    Spec (.of (CubicInfinityChart K d)) ⟶ infinity (K := K) :=
  Spec.map (CommRingCat.ofHom (cubicInfinityLocalization d))

private def cubicInfinityToCurve (d : Multiplicative (ZMod 3)) :
    Spec (.of (CubicInfinityChart K d)) ⟶ curve (K := K) :=
  Spec.map (CommRingCat.ofHom (cubicInfinityRingMap d)) ≫ infinityInclusion

def affineCubicDeck (d : Multiplicative (ZMod 3)) : affine (K := K) ⟶ affine (K := K) :=
  Spec.map (CommRingCat.ofHom (affineCubicDeckRing d).toRingHom)

private abbrev cubicIntersectionRing (d : Multiplicative (ZMod 3)) : CommRingCat :=
  pushout (CommRingCat.ofHom (cubicInfinityLocalization (K := K) d))
    (CommRingCat.ofHom (infinityOverlapMap (K := K)))

private def cubicIntersectionLeft (d : Multiplicative (ZMod 3)) :
    CubicInfinityChart K d →+* cubicIntersectionRing (K := K) d :=
  (pushout.inl (CommRingCat.ofHom (cubicInfinityLocalization (K := K) d))
    (CommRingCat.ofHom (infinityOverlapMap (K := K)))).hom
private def cubicIntersectionRight (d : Multiplicative (ZMod 3)) :
    OverlapAlgebra K →+* cubicIntersectionRing (K := K) d :=
  (pushout.inr (CommRingCat.ofHom (cubicInfinityLocalization (K := K) d))
    (CommRingCat.ofHom (infinityOverlapMap (K := K)))).hom

private theorem cubicIntersection_compatible (d : Multiplicative (ZMod 3)) :
    (cubicIntersectionLeft (K := K) d).comp (cubicInfinityLocalization d) =
      (cubicIntersectionRight (K := K) d).comp infinityOverlapMap :=
  congrArg CommRingCat.Hom.hom (pushout.condition
    (f := CommRingCat.ofHom (cubicInfinityLocalization (K := K) d))
    (g := CommRingCat.ofHom (infinityOverlapMap (K := K))))

private def cubicIntersectionOverlapMap (d : Multiplicative (ZMod 3)) :
    OverlapAlgebra K →+* cubicIntersectionRing (K := K) d :=
  jointInfinityToOverlap d (cubicIntersectionLeft d) (cubicIntersectionRight d)
    (cubicIntersection_compatible d)

private theorem cubicIntersection_infinity (d : Multiplicative (ZMod 3)) :
    (cubicIntersectionOverlapMap (K := K) d).comp infinityOverlapMap =
      (cubicIntersectionLeft d).comp (cubicInfinityRingMap d) := by
  apply RingHom.ext
  intro x
  exact jointInfinityToOverlap_coefficient d (cubicIntersectionLeft d) (cubicIntersectionRight d)
    (cubicIntersection_compatible d) x

private theorem cubicIntersection_affine (d : Multiplicative (ZMod 3)) :
    (cubicIntersectionOverlapMap (K := K) d).comp affineOverlapMap =
      ((cubicIntersectionRight d).comp affineOverlapMap).comp (affineCubicDeckRing d).toRingHom :=
  jointInfinityToOverlap_affine d _ _ _

private theorem cubicIntersection_gluing (d : Multiplicative (ZMod 3)) :
    Spec.map (CommRingCat.ofHom (cubicIntersectionLeft (K := K) d)) ≫ cubicInfinityToCurve d =
      Spec.map (CommRingCat.ofHom (cubicIntersectionRight (K := K) d)) ≫
        (toAffine ≫ affineCubicDeck d ≫ affineInclusion) := by
  have hi : Spec.map (CommRingCat.ofHom (cubicIntersectionLeft (K := K) d)) ≫
      Spec.map (CommRingCat.ofHom (cubicInfinityRingMap d)) =
    Spec.map (CommRingCat.ofHom (cubicIntersectionOverlapMap (K := K) d)) ≫ toInfinity := by
    calc
      _ = Spec.map (CommRingCat.ofHom ((cubicIntersectionLeft d).comp (cubicInfinityRingMap d))) :=
        specMap_comp_ring _ _
      _ = Spec.map (CommRingCat.ofHom ((cubicIntersectionOverlapMap d).comp infinityOverlapMap)) :=
        congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (cubicIntersection_infinity d).symm
      _ = _ := (specMap_comp_ring infinityOverlapMap (cubicIntersectionOverlapMap d)).symm
  have ha : Spec.map (CommRingCat.ofHom (cubicIntersectionRight (K := K) d)) ≫
      toAffine ≫ affineCubicDeck d =
    Spec.map (CommRingCat.ofHom (cubicIntersectionOverlapMap (K := K) d)) ≫ toAffine := by
    calc
      _ = Spec.map (CommRingCat.ofHom (((cubicIntersectionRight d).comp affineOverlapMap).comp
          (affineCubicDeckRing d).toRingHom)) := by
        rw [← Category.assoc]
        exact (congrArg (fun f => f ≫ affineCubicDeck (K := K) d)
          (specMap_comp_ring affineOverlapMap (cubicIntersectionRight d))).trans
            (specMap_comp_ring (affineCubicDeckRing d).toRingHom _)
      _ = Spec.map (CommRingCat.ofHom ((cubicIntersectionOverlapMap d).comp affineOverlapMap)) :=
        congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (cubicIntersection_affine d).symm
      _ = _ := (specMap_comp_ring affineOverlapMap (cubicIntersectionOverlapMap d)).symm
  unfold cubicInfinityToCurve
  calc
    _ = Spec.map (CommRingCat.ofHom (cubicIntersectionOverlapMap (K := K) d)) ≫
      (toInfinity ≫ infinityInclusion) := by rw [← Category.assoc, hi, Category.assoc]
    _ = Spec.map (CommRingCat.ofHom (cubicIntersectionOverlapMap (K := K) d)) ≫
      (toAffine ≫ affineInclusion) := by
      exact congrArg (fun f => Spec.map (CommRingCat.ofHom (cubicIntersectionOverlapMap (K := K) d)) ≫ f)
        (pushout.condition (f := toAffine (K := K)) (g := toInfinity (K := K))).symm
    _ = _ := by rw [← Category.assoc, ← ha]; simp only [Category.assoc]

private def cubicInfinityCoverMap (d : Multiplicative (ZMod 3)) :
    ∀ i : (cubicInfinityCover (K := K) d).I₀,
      (cubicInfinityCover (K := K) d).openCover.X i ⟶ curve (K := K)
  | false => cubicInfinityToCurve d
  | true => toAffine ≫ affineCubicDeck d ≫ affineInclusion

private theorem cubicInfinityCover_gluing (d : Multiplicative (ZMod 3)) :
    ∀ i j, pullback.fst ((cubicInfinityCover (K := K) d).f i)
      ((cubicInfinityCover (K := K) d).f j) ≫ cubicInfinityCoverMap d i =
        pullback.snd _ _ ≫ cubicInfinityCoverMap d j := by
  have hc : pullback.fst ((cubicInfinityCover (K := K) d).f false)
      ((cubicInfinityCover (K := K) d).f true) ≫ cubicInfinityCoverMap d false =
    pullback.snd _ _ ≫ cubicInfinityCoverMap d true := by
    exact pullback_gluing _ _ _ _ (isPullback_SpecMap_pushout
      (CommRingCat.ofHom (cubicInfinityLocalization (K := K) d))
      (CommRingCat.ofHom (infinityOverlapMap (K := K)))) _ _ (cubicIntersection_gluing d)
  intro i j
  cases i <;> cases j
  · have he : pullback.fst ((cubicInfinityCover (K := K) d).f false)
        ((cubicInfinityCover (K := K) d).f false) = pullback.snd _ _ := by
      apply (cancel_mono ((cubicInfinityCover (K := K) d).f false)).mp
      exact pullback.condition
    rw [he]
  · exact hc
  · exact pullback_gluing_swap _ _ _ _ hc
  · have he : pullback.fst ((cubicInfinityCover (K := K) d).f true)
        ((cubicInfinityCover (K := K) d).f true) = pullback.snd _ _ := by
      apply (cancel_mono ((cubicInfinityCover (K := K) d).f true)).mp
      exact pullback.condition
    rw [he]

def infinityCubicDeckToCurve (d : Multiplicative (ZMod 3)) : infinity (K := K) ⟶ curve (K := K) :=
  (cubicInfinityCover (K := K) d).openCover.glueMorphisms
    (cubicInfinityCoverMap d) (cubicInfinityCover_gluing d)

private theorem toInfinity_cubicDeck (d : Multiplicative (ZMod 3)) :
    toInfinity (K := K) ≫ infinityCubicDeckToCurve d =
      toAffine ≫ affineCubicDeck d ≫ affineInclusion :=
  (cubicInfinityCover (K := K) d).openCover.ι_glueMorphisms _ _ true

def cubicDeck (d : Multiplicative (ZMod 3)) : curve (K := K) ⟶ curve (K := K) :=
  pushout.desc (affineCubicDeck d ≫ affineInclusion) (infinityCubicDeckToCurve d)
    (toInfinity_cubicDeck d).symm

@[simp] theorem affineInclusion_cubicDeck (d : Multiplicative (ZMod 3)) :
    affineInclusion (K := K) ≫ cubicDeck d = affineCubicDeck d ≫ affineInclusion :=
  pushout.inl_desc _ _ _
@[simp] theorem infinityInclusion_cubicDeck (d : Multiplicative (ZMod 3)) :
    infinityInclusion (K := K) ≫ cubicDeck d = infinityCubicDeckToCurve d :=
  pushout.inr_desc _ _ _

private theorem specMap_ker_zero {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Injective f) :
    (Spec.map (CommRingCat.ofHom f)).ker = ⊥ := by
  have hi : Function.Injective (Spec.map (CommRingCat.ofHom f)).appTop.hom := by
    intro x y he
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of A)).hom).1
    apply hf
    have hn := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f)
    have hx := ConcreteCategory.congr_hom hn x
    have hy := ConcreteCategory.congr_hom hn y
    exact hx.symm.trans ((congrArg (Scheme.ΓSpecIso (.of B)).hom he).trans hy)
  exact Scheme.IdealSheafData.ext_of_isAffine (by
    simpa only [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply] using
      (RingHom.injective_iff_ker_eq_bot _).mp hi)

private theorem toInfinity_ker_zero : (toInfinity (K := K)).ker = ⊥ := by
  apply specMap_ker_zero
  have ht : algebraMap K[X] (InfinityAlgebra K) X ∈ nonZeroDivisors (InfinityAlgebra K) := by
    apply mem_nonZeroDivisors_iff_left.mpr
    intro z hz
    rw [← Algebra.smul_def] at hz
    exact (smul_eq_zero_iff_right (X_ne_zero : (X : K[X]) ≠ 0)).mp hz
  apply IsLocalization.injective (S := OverlapAlgebra K)
    (M := Submonoid.powers (algebraMap K[X] (InfinityAlgebra K) X))
  rintro x ⟨n, rfl⟩
  exact pow_mem ht n

private instance curve_separated : (curve (K := K)).IsSeparated := ⟨by
  rw [← terminal.comp_from (structureMap (K := K))]
  infer_instance⟩

private theorem curve_ext_on_affine (f g : curve (K := K) ⟶ curve (K := K))
    (h : affineInclusion ≫ f = affineInclusion ≫ g) : f = g := by
  exact pushout_ext_of_right_dense toAffine toInfinity toInfinity_ker_zero f g h

private theorem affineCubicDeckRing_mul (d e : Multiplicative (ZMod 3)) :
    (affineCubicDeckRing (K := K) (d * e)).toRingHom =
      (affineCubicDeckRing e).toRingHom.comp (affineCubicDeckRing d).toRingHom := by
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro c
      change affineCubicDeckRing (d * e) (algebraMap K[X] (AffineAlgebra K) (C c)) =
        affineCubicDeckRing e (affineCubicDeckRing d
          (algebraMap K[X] (AffineAlgebra K) (C c)))
      simp only [RingHom.comp_apply, affineCubicDeckRing_constant]
    · change affineCubicDeckRing (d * e) (algebraMap K[X] (AffineAlgebra K) X) =
        affineCubicDeckRing e (affineCubicDeckRing d (algebraMap K[X] (AffineAlgebra K) X))
      rw [affineCubicDeckRing_coefficient, affineCubicDeckRing_coefficient, map_add,
        affineCubicDeckRing_coefficient, AlgEquiv.commutes]
      change algebraMap K[X] (AffineAlgebra K) X +
          algebraMap K (AffineAlgebra K) (primeASConstant 3 (d.toAdd + e.toAdd)) = _
      rw [map_add, map_add]
      abel
  · change affineCubicDeckRing (d * e) (quadraticKummerGenerator (X ^ 3 - X : K[X])) =
      affineCubicDeckRing e (affineCubicDeckRing d (quadraticKummerGenerator (X ^ 3 - X : K[X])))
    rw [affineCubicDeckRing_root, affineCubicDeckRing_root, affineCubicDeckRing_root]

private theorem affineCubicDeck_mul (d e : Multiplicative (ZMod 3)) :
    affineCubicDeck (K := K) d ≫ affineCubicDeck e = affineCubicDeck (d * e) := by
  unfold affineCubicDeck
  exact (specMap_comp_ring (affineCubicDeckRing e).toRingHom
    (affineCubicDeckRing d).toRingHom).trans
      (congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (affineCubicDeckRing_mul e d).symm |>.trans
        (congrArg (fun f => Spec.map (CommRingCat.ofHom (affineCubicDeckRing (K := K) f).toRingHom))
          (mul_comm e d)))

private theorem affineCubicDeck_one : affineCubicDeck (K := K) 1 = 𝟙 _ := by
  have h : (affineCubicDeckRing (K := K) 1).toRingHom = RingHom.id _ := by
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro c
        exact affineCubicDeckRing_constant 1 c
      · change affineCubicDeckRing 1 (algebraMap K[X] (AffineAlgebra K) X) = _
        rw [affineCubicDeckRing_coefficient]
        change algebraMap K[X] (AffineAlgebra K) X +
          algebraMap K (AffineAlgebra K) (primeASConstant 3 0) = _
        simp only [map_zero, add_zero]
        rfl
    · exact affineCubicDeckRing_root 1
  unfold affineCubicDeck
  rw [h]
  exact Spec.map_id _

theorem cubicDeck_mul (d e : Multiplicative (ZMod 3)) :
    cubicDeck (K := K) d ≫ cubicDeck e = cubicDeck (d * e) := by
  apply curve_ext_on_affine
  rw [← Category.assoc, affineInclusion_cubicDeck, Category.assoc,
    affineInclusion_cubicDeck, ← Category.assoc, affineCubicDeck_mul,
    affineInclusion_cubicDeck]

theorem cubicDeck_one : cubicDeck (K := K) 1 = 𝟙 _ := by
  apply curve_ext_on_affine
  rw [affineInclusion_cubicDeck, affineCubicDeck_one, Category.id_comp, Category.comp_id]

def cubicDeckAut (d : Multiplicative (ZMod 3)) : Aut (curve (K := K)) where
  hom := cubicDeck d
  inv := cubicDeck d⁻¹
  hom_inv_id := by rw [cubicDeck_mul, mul_inv_cancel, cubicDeck_one]
  inv_hom_id := by rw [cubicDeck_mul, inv_mul_cancel, cubicDeck_one]

theorem cubicDeck_reflection (d : Multiplicative (ZMod 3)) :
    cubicDeck (K := K) d ≫ reflection = reflection ≫ cubicDeck d := by
  apply curve_ext_on_affine
  have hl : affineInclusion (K := K) ≫ cubicDeck d ≫ reflection =
      (affineCubicDeck d ≫ affineReflection) ≫ affineInclusion := by
    rw [← Category.assoc, affineInclusion_cubicDeck, Category.assoc, affineInclusion_reflection]
    simp only [Category.assoc]
  have hr' : affineInclusion (K := K) ≫ reflection ≫ cubicDeck d =
      (affineReflection ≫ affineCubicDeck d) ≫ affineInclusion := by
    rw [← Category.assoc, affineInclusion_reflection, Category.assoc, affineInclusion_cubicDeck]
    simp only [Category.assoc]
  rw [hl, hr']
  apply congrArg (fun f => f ≫ affineInclusion (K := K))
  have hr : (affineCubicDeckRing (K := K) d).toRingHom.comp
      (quadraticKummerDeckEquiv (X ^ 3 - X : K[X]) (-1)).toRingHom =
    (quadraticKummerDeckEquiv (X ^ 3 - X : K[X]) (-1)).toRingHom.comp
      (affineCubicDeckRing d).toRingHom := by
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro c
        change affineCubicDeckRing d (quadraticKummerDeckEquiv _ (-1)
            (algebraMap K[X] (AffineAlgebra K) (C c))) =
          quadraticKummerDeckEquiv _ (-1) (affineCubicDeckRing d
            (algebraMap K[X] (AffineAlgebra K) (C c)))
        rw [AlgEquiv.commutes, affineCubicDeckRing_constant, AlgEquiv.commutes]
      · change affineCubicDeckRing d (quadraticKummerDeckEquiv _ (-1)
            (algebraMap K[X] (AffineAlgebra K) X)) =
          quadraticKummerDeckEquiv _ (-1) (affineCubicDeckRing d
            (algebraMap K[X] (AffineAlgebra K) X))
        rw [AlgEquiv.commutes, affineCubicDeckRing_base, AlgEquiv.commutes]
    · have hn : quadraticKummerDeckEquiv (X ^ 3 - X : K[X]) (-1)
          (quadraticKummerGenerator (X ^ 3 - X : K[X])) =
        -quadraticKummerGenerator (X ^ 3 - X : K[X]) := by
        change quadraticKummerDeck (X ^ 3 - X : K[X]) (-1) (quadraticKummerGenerator _) = _
        rw [quadraticKummerDeck_generator]
        norm_num
      change affineCubicDeckRing d (quadraticKummerDeckEquiv _ (-1) (quadraticKummerGenerator _)) =
        quadraticKummerDeckEquiv _ (-1) (affineCubicDeckRing d (quadraticKummerGenerator _))
      rw [hn, map_neg, affineCubicDeckRing_root, hn]
  unfold affineCubicDeck affineReflection
  exact (specMap_comp_ring (quadraticKummerDeckEquiv (X ^ 3 - X : K[X]) (-1)).toRingHom
    (affineCubicDeckRing d).toRingHom).trans
      ((congrArg (fun f => Spec.map (CommRingCat.ofHom f)) hr).trans
        (specMap_comp_ring (affineCubicDeckRing d).toRingHom
          (quadraticKummerDeckEquiv (X ^ 3 - X : K[X]) (-1)).toRingHom).symm)

end Ladic.GaussianProper
