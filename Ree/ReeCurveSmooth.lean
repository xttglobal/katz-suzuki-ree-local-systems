/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ReeCurveProper
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
public import Mathlib.RingTheory.RingHom.Smooth
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Basic

@[expose] public noncomputable section

/-! # Smoothness of the compactified cubic curve

For v³-u^k v-b(u), k>0, b(0)=0 and b'(0)≠0, the two partial derivatives
generate the unit ideal in the coordinate ring. Indeed, a prime containing
both derivatives contains u, then v by the equation, and then the nonzero
constant b'(0), a contradiction. Localizing at either partial derivative
gives an explicit submersive presentation. Smoothness descends from these
principal opens and is transported to the infinity-chart algebra. The
affine and infinity charts then prove smoothness of the glued curve.

This is the classical hypersurface Jacobian argument. The published phase
attribution is inherited from ReeInfinityChart.
-/

namespace Ree.InfinityChart
open Polynomial Ladic CategoryTheory CategoryTheory.Limits AlgebraicGeometry

abbrev Plane (K : Type) [CommRing K] := MvPolynomial (Fin 2) K

def hypersurface {K : Type} [CommRing K] (k : ℕ) (b : K[X]) : Plane K :=
  MvPolynomial.X 1 ^ 3 -
    (MvPolynomial.X 0 ^ k * MvPolynomial.X 1 + Polynomial.aeval (MvPolynomial.X 0) b)

abbrev HypersurfaceRing {K : Type} [CommRing K] (F : Plane K) :=
  Plane K ⧸ Ideal.span (Set.range (fun _ : Unit => F))

def partialImage {K : Type} [CommRing K] (F : Plane K) (i : Fin 2) :
    HypersurfaceRing F := Ideal.Quotient.mk _ (MvPolynomial.pderiv i F)

/-- Inverting a partial derivative produces a submersive presentation,
including the localization relation. -/
theorem partial_localization_smooth {K : Type} [CommRing K]
    (F : Plane K) (i : Fin 2) :
    Algebra.Smooth K (Localization.Away (partialImage F i)) := by
  let P : Algebra.PreSubmersivePresentation K (HypersurfaceRing F) (Fin 2) Unit :=
    Algebra.PreSubmersivePresentation.naive (v := fun _ : Unit => F)
      (fun _ => i) (fun _ _ _ => Subsingleton.elim _ _)
  have hJ : P.jacobian = partialImage F i := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
    change Ideal.Quotient.mk _ P.jacobiMatrix.det = _
    rw [Matrix.det_unique]
    simp only [P, Algebra.PreSubmersivePresentation.jacobiMatrix_naive, partialImage]
  let d := partialImage F i
  have hd : IsUnit (algebraMap (HypersurfaceRing F) (Localization.Away d) d) :=
    IsLocalization.Away.algebraMap_isUnit _
  let Q : Algebra.SubmersivePresentation K (Localization.Away d) _ _ :=
    { toPreSubmersivePresentation :=
        .comp (.localizationAway (Localization.Away d) d) P
      jacobian_isUnit := by
        rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
          Algebra.PreSubmersivePresentation.localizationAway_jacobian, hJ, Algebra.smul_def]
        exact hd.mul hd }
  letI := Q.isStandardSmooth
  infer_instance

variable {K : Type} [Field K] [CharP K 3]

theorem hypersurface_partial_v (k : ℕ) (b : K[X]) :
    MvPolynomial.pderiv 1 (hypersurface k b) = -(MvPolynomial.X 0 ^ k : Plane K) := by
  have h3 : (3 : Plane K) = 0 := CharP.cast_eq_zero _ 3
  simp [hypersurface, Derivation.leibniz, Derivation.leibniz_pow,
    Derivation.map_aeval, MvPolynomial.pderiv_X, Pi.single_apply,
    smul_eq_mul, nsmul_eq_mul, h3]

theorem hypersurface_partial_u (k : ℕ) (b : K[X]) :
    MvPolynomial.pderiv 0 (hypersurface k b) =
      -(((k : Plane K) * MvPolynomial.X 0 ^ (k-1)) * MvPolynomial.X 1 +
        Polynomial.aeval (MvPolynomial.X 0) b.derivative) := by
  simp [hypersurface, Derivation.leibniz, Derivation.leibniz_pow,
    Derivation.map_aeval, MvPolynomial.pderiv_X, Pi.single_apply,
    smul_eq_mul, nsmul_eq_mul] <;> ring

/-- No residue field of the curve can annihilate both partial derivatives. -/
theorem hypersurface_jacobian_spans (k : ℕ) (hk : 0 < k) (b : K[X])
    (hb : b.eval 0 = 0) (hb' : b.derivative.eval 0 ≠ 0) :
    Ideal.span (Set.range (partialImage (hypersurface k b))) = ⊤ := by
  classical
  by_contra htop
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ htop
  letI := hm
  let Q := HypersurfaceRing (hypersurface k b)
  let L := Q ⧸ m
  letI : Field L := Ideal.Quotient.field m
  let φ : Plane K →ₐ[K] L :=
    (Ideal.Quotient.mkₐ K m).comp (Ideal.Quotient.mkₐ K _)
  have hd (i : Fin 2) : φ (MvPolynomial.pderiv i (hypersurface k b)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span ⟨i, rfl⟩))
  have hrel : φ (hypersurface k b) = 0 := by
    have hr : Ideal.Quotient.mk (Ideal.span (Set.range (fun _ : Unit => hypersurface k b)))
        (hypersurface k b) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨(), rfl⟩)
    change Ideal.Quotient.mk m (Ideal.Quotient.mk
      (Ideal.span (Set.range (fun _ : Unit => hypersurface k b))) (hypersurface k b)) = 0
    rw [hr, map_zero]
  have hu : φ (MvPolynomial.X 0) = 0 := by
    have hv := hd 1
    rw [hypersurface_partial_v, map_neg, map_pow, neg_eq_zero] at hv
    exact eq_zero_of_pow_eq_zero hv
  have hp (p : K[X]) : φ (Polynomial.aeval (MvPolynomial.X 0) p) =
      algebraMap K L (p.eval 0) := by
    rw [← Polynomial.aeval_algHom_apply, hu]
    simp [Polynomial.aeval_def, Polynomial.eval₂_at_zero, coeff_zero_eq_eval_zero]
  have hv : φ (MvPolynomial.X 1) = 0 := by
    have hr := hrel
    simp only [hypersurface, map_sub, map_add, map_mul, map_pow, hu,
      zero_pow hk.ne', zero_mul, zero_add, hp, hb, map_zero, sub_zero] at hr
    exact eq_zero_of_pow_eq_zero hr
  have hc := hd 0
  rw [hypersurface_partial_u, map_neg, map_add, map_mul, hv, mul_zero, zero_add, hp,
    neg_eq_zero] at hc
  exact hb' ((algebraMap K L).injective (hc.trans (map_zero _).symm))

theorem hypersurface_smooth (k : ℕ) (hk : 0 < k) (b : K[X])
    (hb : b.eval 0 = 0) (hb' : b.derivative.eval 0 ≠ 0) :
    Algebra.Smooth K (HypersurfaceRing (hypersurface k b)) := by
  apply RingHom.smooth_algebraMap.mp
  apply RingHom.Smooth.ofLocalizationSpanTarget _
    (Set.range (partialImage (hypersurface k b))) (hypersurface_jacobian_spans k hk b hb hb')
  rintro ⟨d, i, rfl⟩
  letI := partial_localization_smooth (hypersurface k b) i
  rw [← IsScalarTower.algebraMap_eq]
  exact RingHom.smooth_algebraMap.mpr inferInstance

theorem bivariateEquiv_C (p : K[X]) :
    Polynomial.Bivariate.equivMvPolynomial K (C p) = Polynomial.aeval (MvPolynomial.X 0) p := by
  have he : (Polynomial.Bivariate.equivMvPolynomial K).toAlgHom.comp (Polynomial.CAlgHom (R := K)) =
      Polynomial.aeval (MvPolynomial.X 0 : Plane K) := by
    apply Polynomial.algHom_ext
    simp [Polynomial.Bivariate.equivMvPolynomial_C_X]
  exact AlgHom.congr_fun he p

theorem infinityEquation_plane (n : ℕ) (s : K) :
    Polynomial.Bivariate.equivMvPolynomial K (equation n s) =
      hypersurface (2*scaleExponent n) (X*(quadraticLocalCubicPhase n s).reverse) := by
  change Polynomial.Bivariate.equivMvPolynomial K
    (X^3 - (C (X^(2*scaleExponent n))*X + C (X*(quadraticLocalCubicPhase n s).reverse))) = _
  simp only [map_sub, map_pow, map_add, map_mul, Polynomial.Bivariate.equivMvPolynomial_X,
    bivariateEquiv_C, Polynomial.aeval_X, hypersurface]

/-- The AdjoinRoot algebra, not a replacement curve, has the two-variable presentation. -/
def infinityPlaneEquiv (n : ℕ) (s : K) :
    CoordinateAlgebra n s ≃ₐ[K]
      HypersurfaceRing (hypersurface (2*scaleExponent n)
        (X*(quadraticLocalCubicPhase n s).reverse)) := by
  apply Ideal.quotientEquivAlg (Ideal.span {equation n s}) _ (Polynomial.Bivariate.equivMvPolynomial K)
  rw [Ideal.map_span, Set.image_singleton]
  change Ideal.span (Set.range (fun _ : Unit =>
      hypersurface (2*scaleExponent n) (X*(quadraticLocalCubicPhase n s).reverse))) =
    Ideal.span {Polynomial.Bivariate.equivMvPolynomial K (equation n s)}
  rw [infinityEquation_plane]
  congr 1
  ext p
  simp

theorem infinityAlgebra_smooth (n : ℕ) (s : K) (hs : s ≠ 0) :
    Algebra.Smooth K (CoordinateAlgebra n s) := by
  have hb := infinity_linear_coefficient n s hs
  have hpos : 0 < 2*scaleExponent n := Nat.mul_pos (by decide) (scaleExponent_pos n)
  letI := hypersurface_smooth (2*scaleExponent n) hpos
    (X*(quadraticLocalCubicPhase n s).reverse) (by simp) (by rw [hb.1]; exact hb.2)
  exact Algebra.Smooth.of_equiv (infinityPlaneEquiv n s).symm

theorem infinityStructure_smooth (n : ℕ) (s : K) (hs : s ≠ 0) :
    Smooth (infinityStructure n s) := by
  letI := infinityAlgebra_smooth n s hs
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap K[X] (CoordinateAlgebra n s))) ≫
    Spec.map (CommRingCat.ofHom (C : K →+* K[X])))
  rw [← Spec.map_comp]
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr inferInstance)

theorem gluedStructure_smooth (n : ℕ) (s : K) (hs : s ≠ 0) :
    Smooth (gluedStructure n s hs) := by
  letI := (chartInclusions_open n s hs).1
  letI := (chartInclusions_open n s hs).2
  apply property_of_binary_source (@Smooth) (affineInclusion n s hs)
    (infinityInclusion n s hs) (chartInclusions_cover n s hs)
  · rw [affineInclusion_structure]
    exact quadraticLocalCurve_smooth n s
  · rw [infinityInclusion_structure]
    exact infinityStructure_smooth n s hs

theorem gluedStructure_smooth_proper (n : ℕ) (s : K) (hs : s ≠ 0) :
    Smooth (gluedStructure n s hs) ∧ IsProper (gluedStructure n s hs) :=
  ⟨gluedStructure_smooth n s hs, gluedStructure_proper n s hs⟩

end Ree.InfinityChart
