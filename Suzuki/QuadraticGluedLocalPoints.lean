/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.QuadraticGluedPointChange
import Suzuki.LocalSchemeChart

/-! Points of the glued residue curve with a local coefficient ring lie in
one of the two charts, and are therefore given by an algebra map out of
one of the two chart algebras. Across the two charts the coordinates are
determined by the coordinate change on the principal overlap.
-/

namespace Suzuki

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

universe u

variable {K : Type u} [Field K]

instance quadraticAffineChartInclusion_isOpenImmersion (n : ℕ) :
    IsOpenImmersion (quadraticAffineChartInclusion (K := K) n) :=
  quadraticGluedAffineInclusion_isOpenImmersion n

instance quadraticInfinityChartInclusion_isOpenImmersion (n : ℕ) :
    IsOpenImmersion (quadraticInfinityChartInclusion (K := K) n) :=
  quadraticGluedInfinityInclusion_isOpenImmersion n

theorem quadraticGluedCurve_localPoint_cases (n : ℕ) {R : Type u} [CommRing R] [Algebra K R]
    [IsLocalRing R] (k : Spec (CommRingCat.of R) ⟶ quadraticGluedCurve (K := K) n)
    (hk : k ≫ quadraticGluedCurveStructureMap (K := K) n =
      Spec.map (CommRingCat.ofHom (algebraMap K R))) :
    (∃ φ : ASAlgebra (quadraticASPolynomial (K := K) n) →ₐ[K] R,
        quadraticGluedASPoint n φ = k) ∨
    (∃ ψ : QuadraticInfinityAlgebra K n →ₐ[K] R,
        quadraticGluedInfinityChartPoint n ψ = k) := by
  rcases specLocal_openPushout_factor (R := R) (quadraticCurveOverlapToAffine (K := K) n)
      (quadraticCurveOverlapToInfinity (K := K) n) k with ⟨a, ha⟩ | ⟨b, hb⟩
  · obtain ⟨g, rfl⟩ :=
      Spec.map_surjective (R := CommRingCat.of (ASAlgebra (quadraticASPolynomial (K := K) n)))
        (S := CommRingCat.of R) a
    have hcomm : CommRingCat.ofHom (algebraMap K (ASAlgebra (quadraticASPolynomial (K := K) n)))
        ≫ g = CommRingCat.ofHom (algebraMap K R) := by
      apply Spec.map_injective
      rw [Spec.map_comp]
      have h2 : Spec.map g ≫ quadraticAffineChartInclusion (K := K) n = k := ha
      calc Spec.map g ≫ Spec.map (CommRingCat.ofHom
            (algebraMap K (ASAlgebra (quadraticASPolynomial (K := K) n))))
          = Spec.map g ≫ quadraticAffineChartInclusion (K := K) n
              ≫ quadraticGluedCurveStructureMap (K := K) n := by
            rw [quadraticAffineChartInclusion_over]
        _ = k ≫ quadraticGluedCurveStructureMap (K := K) n := by rw [← Category.assoc, h2]
        _ = _ := hk
    refine Or.inl ⟨{ g.hom with commutes' := fun x => ?_ }, ?_⟩
    · exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hcomm) x
    · rw [quadraticGluedASPoint]
      exact ha
  · obtain ⟨g, rfl⟩ :=
      Spec.map_surjective (R := CommRingCat.of (QuadraticInfinityAlgebra K n))
        (S := CommRingCat.of R) b
    have hcomm : CommRingCat.ofHom (algebraMap K (QuadraticInfinityAlgebra K n))
        ≫ g = CommRingCat.ofHom (algebraMap K R) := by
      apply Spec.map_injective
      rw [Spec.map_comp]
      have h2 : Spec.map g ≫ quadraticInfinityChartInclusion (K := K) n = k := hb
      calc Spec.map g ≫ Spec.map (CommRingCat.ofHom
            (algebraMap K (QuadraticInfinityAlgebra K n)))
          = Spec.map g ≫ quadraticInfinityChartInclusion (K := K) n
              ≫ quadraticGluedCurveStructureMap (K := K) n := by
            rw [quadraticInfinityChartInclusion_over]
        _ = k ≫ quadraticGluedCurveStructureMap (K := K) n := by rw [← Category.assoc, h2]
        _ = _ := hk
    refine Or.inr ⟨{ g.hom with commutes' := fun x => ?_ }, ?_⟩
    · exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hcomm) x
    · rw [quadraticGluedInfinityChartPoint]
      exact hb

/-- If an affine chart point and an infinity chart point of the glued curve with
values in a field agree, then the affine coordinate `u` is nonzero: the two chart
images meet exactly in the principal open `u ≠ 0`. -/
theorem quadraticGluedChartPoint_U_ne_zero (n : ℕ) {F : Type u} [Field F] [Algebra K F]
    (φ : ASAlgebra (quadraticASPolynomial (K := K) n) →ₐ[K] F)
    (ψ : QuadraticInfinityAlgebra K n →ₐ[K] F)
    (hEq : quadraticGluedASPoint (K := K) n φ = quadraticGluedInfinityChartPoint n ψ) :
    φ (quadraticASU n) ≠ 0 := by
  intro h0
  have hpt : pushout.inl (quadraticCurveOverlapToAffine (K := K) n)
        (quadraticCurveOverlapToInfinity (K := K) n)
        (Spec.map (CommRingCat.ofHom φ.toRingHom) (IsLocalRing.closedPoint F)) =
      pushout.inr (quadraticCurveOverlapToAffine (K := K) n)
        (quadraticCurveOverlapToInfinity (K := K) n)
        (Spec.map (CommRingCat.ofHom ψ.toRingHom) (IsLocalRing.closedPoint F)) := by
    have hh := congrArg
      (fun k : Spec (CommRingCat.of F) ⟶ quadraticGluedCurve (K := K) n =>
        k (IsLocalRing.closedPoint F)) hEq
    exact hh
  obtain ⟨z, hz, -⟩ := (openPushout_inl_eq_inr_iff _ _ _ _).mp hpt
  have hrange : PrimeSpectrum.comap (φ.toRingHom) (IsLocalRing.closedPoint F) ∈
      Set.range (PrimeSpectrum.comap
        (algebraMap (ASAlgebra (quadraticASPolynomial (K := K) n))
          (QuadraticAffineOverlap K n))) := ⟨z, hz⟩
  rw [PrimeSpectrum.localization_away_comap_range _ (quadraticASU (K := K) n),
    SetLike.mem_coe, PrimeSpectrum.mem_basicOpen] at hrange
  refine hrange ?_
  show quadraticASU (K := K) n ∈ Ideal.comap φ.toRingHom (IsLocalRing.closedPoint F).asIdeal
  rw [Ideal.mem_comap]
  show φ (quadraticASU n) ∈ _
  rw [h0]
  exact Ideal.zero_mem _

theorem quadraticGluedASPoint_injective (n : ℕ) {R : Type u} [CommRing R] [Algebra K R] :
    Function.Injective (quadraticGluedASPoint (K := K) (R := R) n) := by
  intro f g hfg
  rw [quadraticGluedASPoint, quadraticGluedASPoint, cancel_mono] at hfg
  exact AlgHom.coe_ringHom_injective (congrArg CommRingCat.Hom.hom (Spec.map_injective hfg))

theorem quadraticGluedInfinityChartPoint_injective (n : ℕ) {R : Type u} [CommRing R]
    [Algebra K R] :
    Function.Injective (quadraticGluedInfinityChartPoint (K := K) (R := R) n) := by
  intro f g hfg
  rw [quadraticGluedInfinityChartPoint, quadraticGluedInfinityChartPoint, cancel_mono] at hfg
  exact AlgHom.coe_ringHom_injective (congrArg CommRingCat.Hom.hom (Spec.map_injective hfg))

/-- Two chart points of the glued curve over a field agree exactly when the
coordinates are related by the coordinate change on the principal overlap. -/
theorem quadraticGluedChartPoint_coords (n : ℕ) {F : Type u} [Field F] [Algebra K F]
    (φ : ASAlgebra (quadraticASPolynomial (K := K) n) →ₐ[K] F)
    (ψ : QuadraticInfinityAlgebra K n →ₐ[K] F)
    (hEq : quadraticGluedASPoint (K := K) n φ = quadraticGluedInfinityChartPoint n ψ) :
    φ (quadraticASU n) * ψ (quadraticInfinityZ n) = 1 ∧
      ψ (quadraticInfinityW n) =
        φ (quadraticASV n) * ψ (quadraticInfinityZ n) ^ (h n + 1) := by
  have hu : φ (quadraticASU (K := K) n) ≠ 0 := quadraticGluedChartPoint_U_ne_zero n φ ψ hEq
  have hv : φ (quadraticASV (K := K) n) ^ 2 + φ (quadraticASV n) =
      φ (quadraticASU n) ^ (h n + 1) + φ (quadraticASU n) ^ (2 * h n + 1) :=
    quadraticASPoint_equation n φ
  have hw := quadraticAS_infinity_change (h n) (φ (quadraticASU (K := K) n))
    (φ (quadraticASV n)) hu hv
  set χ := quadraticInfinityPoint (K := K) n (φ (quadraticASU (K := K) n))⁻¹
    (φ (quadraticASV n) * ((φ (quadraticASU n))⁻¹) ^ (h n + 1)) hw with hχ
  have hchange : quadraticGluedASPoint (K := K) n φ = quadraticGluedInfinityChartPoint n χ :=
    quadraticGluedPoint_change n φ χ (φ (quadraticASU (K := K) n))⁻¹ (mul_inv_cancel₀ hu)
      (quadraticInfinityPoint_Z _ _ _ _) (quadraticInfinityPoint_W _ _ _ _)
  have hchi : χ = ψ :=
    quadraticGluedInfinityChartPoint_injective n (hchange.symm.trans hEq)
  have hZ : ψ (quadraticInfinityZ n) = (φ (quadraticASU (K := K) n))⁻¹ := by
    rw [← hchi, hχ]
    exact quadraticInfinityPoint_Z _ _ _ _
  have hW : ψ (quadraticInfinityW n) =
      φ (quadraticASV n) * ((φ (quadraticASU (K := K) n))⁻¹) ^ (h n + 1) := by
    rw [← hchi, hχ]
    exact quadraticInfinityPoint_W _ _ _ _
  exact ⟨by rw [hZ, mul_inv_cancel₀ hu], by rw [hZ, hW]⟩

end Suzuki
