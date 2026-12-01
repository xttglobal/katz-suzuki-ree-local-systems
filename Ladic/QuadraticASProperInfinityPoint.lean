/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.QuadraticASProperIdealCartier
import Suzuki.OpenPushoutPoints
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.AlgebraicGeometry.FunctionField

/- The same proper Gaussian curve is integral and its affine complement is
one rational point with a discrete valuation stalk. The infinity point is
the (t,z_infinity) prime, transported through an explicit elliptic
coordinate equivalence. -/
noncomputable section
namespace Ladic.GaussianProper
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeierstrassCurve.Affine
open scoped Polynomial.Bivariate
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {K : Type} [Field K] [CharP K 3]

private theorem infinityElliptic_polynomial :
    (quadraticKummerPolynomial (X - X ^ 3 : K[X])).map
      (Polynomial.algEquivAevalNegX : K[X] ≃ₐ[K] K[X]) =
      WeierstrassCurve.Affine.polynomial (quadraticASWeierstrass K) := by
  rw [quadraticASWeierstrass_polynomial]
  simp only [quadraticKummerPolynomial, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  change X ^ 2 - C ((X - X ^ 3 : K[X]).comp (-X)) = _
  simp only [sub_comp, pow_comp, X_comp]
  congr 1
  ring

def infinityEllipticEquiv : InfinityAlgebra K ≃ₐ[K] QuadraticASEllipticAlgebra K :=
  AdjoinRoot.mapAlgEquiv Polynomial.algEquivAevalNegX
    (quadraticKummerPolynomial (X - X ^ 3 : K[X]))
    (WeierstrassCurve.Affine.polynomial (quadraticASWeierstrass K))
    (by rw [infinityElliptic_polynomial])

private theorem infinityElliptic_coordinate :
    infinityEllipticEquiv (algebraMap K[X] (InfinityAlgebra K) X) =
      -quadraticASEllipticX K := by
  simp only [infinityEllipticEquiv, AdjoinRoot.algebraMap_eq,
    AdjoinRoot.coe_mapAlgEquiv, AdjoinRoot.map_of]
  have hx : (Polynomial.algEquivAevalNegX : K[X] ≃ₐ[K] K[X]) X = -X := by
    change (X : K[X]).comp (-X) = -X
    exact X_comp
  change (AdjoinRoot.of (WeierstrassCurve.Affine.polynomial (quadraticASWeierstrass K)))
    ((Polynomial.algEquivAevalNegX : K[X] ≃ₐ[K] K[X]) X) = _
  rw [hx]
  change algebraMap K[X] (QuadraticASEllipticAlgebra K) (-X) = _
  exact map_neg _ X

private theorem infinityElliptic_root :
    infinityEllipticEquiv (quadraticKummerGenerator (X - X ^ 3 : K[X])) =
      quadraticASEllipticY K := by
  simp only [infinityEllipticEquiv, quadraticKummerGenerator,
    AdjoinRoot.coe_mapAlgEquiv, AdjoinRoot.map_root]
  rfl

instance infinity_isDomain : IsDomain (InfinityAlgebra K) :=
  (infinityEllipticEquiv (K := K)).toRingEquiv.toMulEquiv.isDomain
    (QuadraticASEllipticAlgebra K)

instance infinity_isDedekindDomain : IsDedekindDomain (InfinityAlgebra K) := by
  letI : IsIntegrallyClosed (InfinityAlgebra K) :=
    IsIntegrallyClosed.of_equiv (infinityEllipticEquiv (K := K)).symm.toRingEquiv
  letI : Ring.DimensionLEOne (InfinityAlgebra K) :=
    Ring.DimensionLEOne.of_isIntegral K[X] (InfinityAlgebra K)
  letI : IsNoetherianRing (InfinityAlgebra K) := IsNoetherianRing.of_finite K[X] _
  exact {}

private def originEllipticIdeal : Ideal (QuadraticASEllipticAlgebra K) :=
  CoordinateRing.XYIdeal (quadraticASWeierstrass K).toAffine 0 (C 0)

private theorem originEllipticIdeal_eq : originEllipticIdeal (K := K) =
    Ideal.span {quadraticASEllipticX K, quadraticASEllipticY K} := by
  simp only [originEllipticIdeal, CoordinateRing.XYIdeal,
    CoordinateRing.XClass, CoordinateRing.YClass, C_0, sub_zero,
    AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  rfl

private theorem originElliptic_equation :
    (quadraticASWeierstrass K).toAffine.Equation 0 0 := by
  rw [WeierstrassCurve.Affine.equation_zero]
  rfl

def originIdeal : Ideal (InfinityAlgebra K) :=
  (originEllipticIdeal (K := K)).comap (infinityEllipticEquiv (K := K)).toRingHom

theorem originIdeal_eq_span : originIdeal (K := K) =
    Ideal.span {algebraMap K[X] (InfinityAlgebra K) X,
      quadraticKummerGenerator (X - X ^ 3 : K[X])} := by
  let I : Ideal (InfinityAlgebra K) := Ideal.span {algebraMap K[X] (InfinityAlgebra K) X,
    quadraticKummerGenerator (X - X ^ 3 : K[X])}
  have he : I.map (infinityEllipticEquiv (K := K)).toRingHom = originEllipticIdeal := by
    dsimp only [I]
    rw [Ideal.map_span, Set.image_pair]
    change Ideal.span {infinityEllipticEquiv (algebraMap K[X] (InfinityAlgebra K) X),
      infinityEllipticEquiv (quadraticKummerGenerator (X - X ^ 3 : K[X]))} = _
    rw [infinityElliptic_coordinate,
      infinityElliptic_root, originEllipticIdeal_eq, Ideal.span_insert_neg]
  exact (congrArg (Ideal.comap (infinityEllipticEquiv (K := K)).toRingHom) he).symm.trans
    (Ideal.comap_map_of_bijective (I := I) _ (infinityEllipticEquiv (K := K)).bijective)

def originResidueEquiv :
    (InfinityAlgebra K ⧸ (originIdeal (K := K))) ≃ₐ[K] K :=
  (Ideal.quotientEquivAlg (originIdeal (K := K)) (originEllipticIdeal (K := K))
    (infinityEllipticEquiv (K := K))
    (Ideal.map_comap_eq_self_of_equiv (infinityEllipticEquiv (K := K))
      (originEllipticIdeal (K := K))).symm).trans
      (CoordinateRing.quotientXYIdealEquiv (originElliptic_equation (K := K)))

instance originIdeal_isMaximal : (originIdeal (K := K)).IsMaximal :=
  Ideal.Quotient.maximal_of_isField _
    ((originResidueEquiv (K := K)).toRingEquiv.toMulEquiv.isField (Field.toIsField K))

theorem originIdeal_ne_bot : originIdeal (K := K) ≠ ⊥ := by
  intro h
  have hx : algebraMap K[X] (InfinityAlgebra K) X ∈ originIdeal (K := K) := by
    rw [originIdeal_eq_span]
    exact Ideal.subset_span (Set.mem_insert _ _)
  rw [h, Ideal.mem_bot] at hx
  exact X_ne_zero ((FaithfulSMul.algebraMap_injective K[X] (InfinityAlgebra K))
    (hx.trans (map_zero _).symm))

def originPoint : infinity (K := K) := ⟨originIdeal, inferInstance⟩
def infinityPoint : curve (K := K) := infinityInclusion (originPoint (K := K))

theorem toInfinity_mem_range (P : infinity (K := K)) :
    P ∈ Set.range (toInfinity (K := K)) ↔ algebraMap K[X] (InfinityAlgebra K) X ∉ P.asIdeal := by
  change P ∈ Set.range (PrimeSpectrum.comap (algebraMap (InfinityAlgebra K)
    (OverlapAlgebra K))) ↔ _
  rw [PrimeSpectrum.localization_away_comap_range (OverlapAlgebra K)
    (algebraMap K[X] (InfinityAlgebra K) X)]
  rfl

theorem infinity_point_eq_origin_of_not_overlap (P : infinity (K := K))
    (hP : P ∉ Set.range (toInfinity (K := K))) : P = originPoint := by
  rw [toInfinity_mem_range, not_not] at hP
  have hz : quadraticKummerGenerator (X - X ^ 3 : K[X]) ∈ P.asIdeal := by
    apply P.isPrime.mem_of_pow_mem 2
    rw [quadraticKummerGenerator_equation, map_sub, map_pow]
    apply P.asIdeal.sub_mem hP
    change (algebraMap K[X] (InfinityAlgebra K) X) ^ 3 ∈ P.asIdeal
    exact P.asIdeal.pow_mem_of_mem hP 3 (by decide)
  apply PrimeSpectrum.ext
  exact ((Ideal.IsMaximal.eq_of_le (inferInstance : (originIdeal (K := K)).IsMaximal)
    P.isPrime.ne_top) (by
      rw [originIdeal_eq_span]
      exact Ideal.span_le.mpr (by intro x hx; rcases hx with rfl | rfl; exact hP; exact hz))).symm

theorem infinityPoint_not_mem_affine : infinityPoint (K := K) ∉ Set.range affineInclusion := by
  change pushout.inr toAffine toInfinity originPoint ∉ Set.range (pushout.inl toAffine toInfinity)
  rw [Suzuki.openPushout_inr_mem_range_inl_iff, toInfinity_mem_range]
  apply not_not_intro
  change algebraMap K[X] (InfinityAlgebra K) X ∈ originIdeal (K := K)
  rw [originIdeal_eq_span]
  exact Ideal.subset_span (Set.mem_insert _ _)

theorem curve_eq_infinity_of_not_affine (x : curve (K := K))
    (hx : x ∉ Set.range affineInclusion) : x = infinityPoint := by
  rcases curve_covered x with ⟨P, rfl⟩ | ⟨P, rfl⟩
  · exact (hx ⟨P, rfl⟩).elim
  · have hP : P ∉ Set.range (toInfinity (K := K)) := by
      exact fun ⟨Q, hQ⟩ => hx ⟨toAffine Q, by
        change (toAffine ≫ affineInclusion) Q = infinityInclusion P
        have hc : toAffine (K := K) ≫ affineInclusion = toInfinity ≫ infinityInclusion :=
          pushout.condition (f := toAffine (K := K)) (g := toInfinity (K := K))
        rw [hc]
        exact congrArg infinityInclusion hQ⟩
    exact congrArg infinityInclusion (infinity_point_eq_origin_of_not_overlap P hP)

instance overlap_isDomain : IsDomain (OverlapAlgebra K) := by
  apply IsLocalization.Away.isDomain (S := OverlapAlgebra K)
    (x := algebraMap K[X] (InfinityAlgebra K) X)
  intro h
  exact X_ne_zero ((FaithfulSMul.algebraMap_injective K[X] (InfinityAlgebra K))
    (h.trans (map_zero _).symm))

instance overlap_nonempty : Nonempty (overlap (K := K)) := by
  change Nonempty (Spec (.of (OverlapAlgebra K)))
  letI : IsDomain (CommRingCat.of (OverlapAlgebra K)) := overlap_isDomain
  infer_instance

instance infinity_irreducible : IrreducibleSpace (infinity (K := K)) := by
  change IrreducibleSpace (Spec (.of (InfinityAlgebra K)))
  letI : IsDomain (CommRingCat.of (InfinityAlgebra K)) := infinity_isDomain
  infer_instance

instance affine_irreducible : IrreducibleSpace (affine (K := K)) := by
  change IrreducibleSpace (Spec (.of (AffineAlgebra K)))
  letI : IsDomain (CommRingCat.of (AffineAlgebra K)) := inferInstanceAs (IsDomain (AffineAlgebra K))
  infer_instance

theorem affineInclusion_denseRange : DenseRange (affineInclusion (K := K)) := by
  exact Suzuki.openPushout_inl_denseRange toAffine toInfinity
    (IsOpenMap.denseRange_of_isPreirreducibleSpace _ toInfinity.isOpenEmbedding.isOpenMap)

instance curve_integral : AlgebraicGeometry.IsIntegral (curve (K := K)) := by
  have hirr : IrreducibleSpace (curve (K := K)) := by
    apply (irreducibleSpace_def _).mpr
    have h := ((IrreducibleSpace.isIrreducible_univ (affine (K := K))).image
      affineInclusion affineInclusion.continuous.continuousOn).closure
    rwa [Set.image_univ, affineInclusion_denseRange.closure_range] at h
  let F := span (toAffine (K := K)) (toInfinity (K := K))
  letI (i : WalkingSpan) : AlgebraicGeometry.IsReduced (F.obj i) := by
    cases i with
    | none =>
      change AlgebraicGeometry.IsReduced (Spec (.of (OverlapAlgebra K)))
      letI : _root_.IsReduced (CommRingCat.of (OverlapAlgebra K)) := inferInstanceAs
        (_root_.IsReduced (OverlapAlgebra K))
      infer_instance
    | some i =>
      cases i with
      | left =>
        change AlgebraicGeometry.IsReduced (Spec (.of (AffineAlgebra K)))
        letI : _root_.IsReduced (CommRingCat.of (AffineAlgebra K)) := inferInstanceAs
          (_root_.IsReduced (AffineAlgebra K))
        infer_instance
      | right =>
        change AlgebraicGeometry.IsReduced (Spec (.of (InfinityAlgebra K)))
        letI : _root_.IsReduced (CommRingCat.of (InfinityAlgebra K)) := inferInstanceAs
          (_root_.IsReduced (InfinityAlgebra K))
        infer_instance
  letI : ∀ i : (Scheme.IsLocallyDirected.openCover F).I₀,
      AlgebraicGeometry.IsReduced ((Scheme.IsLocallyDirected.openCover F).X i) := by
    intro i
    change WalkingSpan at i
    simpa only [Scheme.IsLocallyDirected.openCover_X] using
      (inferInstance : AlgebraicGeometry.IsReduced (F.obj i))
  exact (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
    ⟨hirr, AlgebraicGeometry.IsReduced.of_openCover _ (Scheme.IsLocallyDirected.openCover F)⟩

def infinityStalkEquiv : (curve (K := K)).presheaf.stalk infinityPoint ≃+*
    Localization.AtPrime (originIdeal (K := K)) :=
  ((asIso ((infinityInclusion (K := K)).stalkMap originPoint)).trans
    (Spec.stalkIso (CommRingCat.of (InfinityAlgebra K)) originPoint)).commRingCatIsoToRingEquiv

instance infinityStalk_isDiscreteValuationRing : IsDiscreteValuationRing
    ((curve (K := K)).presheaf.stalk infinityPoint) := by
  letI : IsDiscreteValuationRing (Localization.AtPrime (originIdeal (K := K))) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
      (InfinityAlgebra K) originIdeal_ne_bot (Localization.AtPrime (originIdeal (K := K)))
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing infinityStalkEquiv.symm

end Ladic.GaussianProper
