/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SchemeBinaryGluing
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Localization.BaseChange
public import Ladic.SchemeBinarySource
public import Ladic.SchemeBinaryIntersectionPullback
public import Ladic.SchemeSeparatedCharts
public import Ladic.SchemeValuativeCharts
public import Ladic.PolynomialValuationExtension

@[expose] public noncomputable section

/-! The reciprocal-chart rational base used by the original characteristic-two
Airy cover is proper over every field. This is the two-affine-chart scheme,
proved directly by separatedness and the valuative coordinate/inverse
alternative, without imposing a characteristic-three coefficient hypothesis. -/

namespace Suzuki.OriginalAiryReciprocalBase
open Polynomial Ladic CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct LaurentPolynomial
variable {K : Type} [Field K]

def laurentCoordinate : K[X] →+* K[T;T⁻¹] :=
  Polynomial.toLaurent

def oppositeCoordinate : K[X] →+* K[T;T⁻¹] :=
  LaurentPolynomial.invert.toRingHom.comp Polynomial.toLaurent

theorem laurentCoordinate_localization :
    letI := (laurentCoordinate (K := K)).toAlgebra
    letI : Module K[X] K[T;T⁻¹] := Algebra.toModule
    IsLocalization.Away (X : K[X]) K[T;T⁻¹] := by
  change IsLocalization.Away (X : K[X]) K[T;T⁻¹]
  infer_instance

theorem oppositeCoordinate_localization :
    letI := (oppositeCoordinate (K := K)).toAlgebra
    letI : Module K[X] K[T;T⁻¹] := Algebra.toModule
    IsLocalization.Away (X : K[X]) K[T;T⁻¹] := by
  exact (IsLocalization.isLocalization_iff_of_ringEquiv
    (Submonoid.powers (X : K[X])) LaurentPolynomial.invert.toRingEquiv).mp
      (inferInstanceAs (IsLocalization.Away (X : K[X]) K[T;T⁻¹]))

def negative : Spec (.of K[T;T⁻¹]) ⟶ Spec (.of K[X]) :=
  Spec.map (CommRingCat.ofHom (oppositeCoordinate (K := K)))

def positive : Spec (.of K[T;T⁻¹]) ⟶ Spec (.of K[X]) :=
  Spec.map (CommRingCat.ofHom (laurentCoordinate (K := K)))

instance negative_open : IsOpenImmersion (negative (K := K)) := by
  letI := (oppositeCoordinate (K := K)).toAlgebra
  letI : Module K[X] K[T;T⁻¹] := Algebra.toModule
  letI := oppositeCoordinate_localization (K := K)
  exact IsOpenImmersion.of_isLocalization (X : K[X])

instance positive_open : IsOpenImmersion (positive (K := K)) := by
  letI := (laurentCoordinate (K := K)).toAlgebra
  letI : Module K[X] K[T;T⁻¹] := Algebra.toModule
  letI := laurentCoordinate_localization (K := K)
  exact IsOpenImmersion.of_isLocalization (X : K[X])

def base : Scheme := pushout (negative (K := K)) positive
def affine : Spec (.of K[X]) ⟶ base (K := K) := pushout.inl _ _
def infinity : Spec (.of K[X]) ⟶ base (K := K) := pushout.inr _ _

instance affine_open : IsOpenImmersion (affine (K := K)) :=
  (binaryGluing_open negative positive).1
instance infinity_open : IsOpenImmersion (infinity (K := K)) :=
  (binaryGluing_open negative positive).2

theorem covered (z : base (K := K)) :
    (∃ x, affine x = z) ∨ (∃ y, infinity y = z) :=
  binaryGluing_jointly_surjective negative positive z

def constants : Spec (.of K[X]) ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (C : K →+* K[X]))

theorem constants_compatible :
    negative (K := K) ≫ constants = positive ≫ constants := by
  change Spec.map (CommRingCat.ofHom oppositeCoordinate) ≫ Spec.map (CommRingCat.ofHom C) =
    Spec.map (CommRingCat.ofHom laurentCoordinate) ≫ Spec.map (CommRingCat.ofHom C)
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext k
  simp [oppositeCoordinate, laurentCoordinate]

def structureMap : base (K := K) ⟶ Spec (.of K) :=
  pushout.desc constants constants constants_compatible

@[simp] theorem affine_structure : affine (K := K) ≫ structureMap = constants :=
  pushout.inl_desc _ _ _
@[simp] theorem infinity_structure : infinity (K := K) ≫ structureMap = constants :=
  pushout.inr_desc _ _ _

instance constants_finiteType : LocallyOfFiniteType (constants (K := K)) :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)

instance structureMap_finiteType : LocallyOfFiniteType (structureMap (K := K)) := by
  apply property_of_binary_source (@LocallyOfFiniteType) affine infinity covered
  · rw [affine_structure]; infer_instance
  · rw [infinity_structure]; infer_instance

instance base_compact : CompactSpace (base (K := K)) :=
  compactSpace_of_binaryCover affine infinity covered

instance structureMap_quasiCompact : QuasiCompact (structureMap (K := K)) := by
  infer_instance

def negativeAlg : K[X] →ₐ[K] K[T;T⁻¹] :=
  { oppositeCoordinate with commutes' := fun k => by simp [oppositeCoordinate] }

def positiveAlg : K[X] →ₐ[K] K[T;T⁻¹] :=
  { laurentCoordinate with commutes' := fun k => by simp [laurentCoordinate] }

def tensorToOverlap : K[X] ⊗[K] K[X] →ₐ[K] K[T;T⁻¹] :=
  Algebra.TensorProduct.lift negativeAlg positiveAlg (fun _ _ => Commute.all _ _)

theorem tensorToOverlap_surjective :
    Function.Surjective (tensorToOverlap (K := K)) := by
  intro f
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    exact ⟨a+b, map_add _ _ _⟩
  | C_mul_T n a =>
    rcases le_total 0 n with hn | hn
    · refine ⟨(C a : K[X]) ⊗ₜ[K] (X^n.toNat : K[X]), ?_⟩
      change LaurentPolynomial.invert (Polynomial.toLaurent (C a)) *
        Polynomial.toLaurent (X ^ n.toNat : K[X]) = _
      rw [Polynomial.toLaurent_C, LaurentPolynomial.invert_C,
        Polynomial.toLaurent_X_pow, Int.toNat_of_nonneg hn]
    · refine ⟨(C a * X^(-n).toNat : K[X]) ⊗ₜ[K] 1, ?_⟩
      change LaurentPolynomial.invert (Polynomial.toLaurent (C a * X ^ (-n).toNat)) *
        Polynomial.toLaurent (1 : K[X]) = _
      rw [map_one, mul_one, map_mul, Polynomial.toLaurent_C,
        Polynomial.toLaurent_X_pow, map_mul, LaurentPolynomial.invert_C,
        LaurentPolynomial.invert_T, Int.toNat_of_nonneg (neg_nonneg.mpr hn), neg_neg]

def pairing : Spec (.of K[T;T⁻¹]) ⟶
    pullback (constants (K := K)) constants :=
  Spec.map (CommRingCat.ofHom tensorToOverlap.toRingHom) ≫
    (pullbackSpecIso K K[X] K[X]).inv

theorem pairing_fst : pairing (K := K) ≫ pullback.fst _ _ = negative := by
  change (Spec.map (CommRingCat.ofHom (tensorToOverlap (K := K)).toRingHom) ≫
    (pullbackSpecIso K (K[X]) (K[X])).inv) ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom oppositeCoordinate)
  rw [Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro p
  change tensorToOverlap (p ⊗ₜ[K] (1 : K[X])) = oppositeCoordinate p
  simp [tensorToOverlap, Algebra.TensorProduct.lift_tmul, negativeAlg]

theorem pairing_snd : pairing (K := K) ≫ pullback.snd _ _ = positive := by
  change (Spec.map (CommRingCat.ofHom (tensorToOverlap (K := K)).toRingHom) ≫
    (pullbackSpecIso K (K[X]) (K[X])).inv) ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom laurentCoordinate)
  rw [Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro p
  change tensorToOverlap ((1 : K[X]) ⊗ₜ[K] p) = laurentCoordinate p
  simp [tensorToOverlap, Algebra.TensorProduct.lift_tmul, positiveAlg]

instance pairing_closed : IsClosedImmersion (pairing (K := K)) := by
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom
      (tensorToOverlap (K := K)).toRingHom)) :=
    IsClosedImmersion.spec_of_surjective _ tensorToOverlap_surjective
  exact (MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) _
    (pullbackSpecIso K K[X] K[X]).inv).mpr this

theorem mixed_closed : IsClosedImmersion
    (pullback.mapDesc (affine (K := K)) infinity structureMap) := by
  have H := binaryGluing_isPullback (negative (K := K)) positive
  let e := pullback.congrHom (affine_structure (K := K)) (infinity_structure (K := K))
  apply (MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion)
    H.isoPullback.hom _).mp
  apply (MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) _ e.hom).mp
  have he : H.isoPullback.hom ≫ pullback.mapDesc affine infinity structureMap ≫
      e.hom = pairing (K := K) := by
    apply pullback.hom_ext
    · simp [e, pairing_fst, pullback.mapDesc, pullback.map, pullback.lift_fst]
      change H.isoPullback.hom ≫ (pullback.lift
        (pullback.fst affine infinity) (pullback.snd affine infinity) _ ≫
        pullback.fst _ _) = _
      rw [pullback.lift_fst]
      exact H.isoPullback_hom_fst
    · simp [e, pairing_snd, pullback.mapDesc, pullback.map, pullback.lift_snd]
      change H.isoPullback.hom ≫ (pullback.lift
        (pullback.fst affine infinity) (pullback.snd affine infinity) _ ≫
        pullback.snd _ _) = _
      rw [pullback.lift_snd]
      exact H.isoPullback_hom_snd
  simpa only [Category.assoc, he] using pairing_closed (K := K)

instance structureMap_separated : IsSeparated (structureMap (K := K)) := by
  letI : IsSeparated (affine (K := K) ≫ structureMap) := by
    rw [affine_structure]
    exact inferInstanceAs (IsSeparated (Spec.map (CommRingCat.ofHom (C : K →+* K[X]))))
  letI : IsSeparated (infinity (K := K) ≫ structureMap) := by
    rw [infinity_structure]
    exact inferInstanceAs (IsSeparated (Spec.map (CommRingCat.ofHom (C : K →+* K[X]))))
  exact separated_of_binaryCover affine infinity covered structureMap mixed_closed

theorem reciprocal_alternative
    {R F : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    [Field F] [Algebra R F] [IsFractionRing R F]
    (i j : K[X] →+* K[T;T⁻¹])
    (hi : letI := i.toAlgebra; IsLocalization.Away (X : K[X]) K[T;T⁻¹])
    (hcij : i.comp C = j.comp C) (hxy : i X * j X = 1)
    (α : K[X] →+* F) (β : K →+* R)
    (hc : α.comp C = (algebraMap R F).comp β) :
    (∃ a : K[X] →+* R, a.comp C = β ∧ (algebraMap R F).comp a = α) ∨
    (∃ (b : K[X] →+* R) (γ : K[T;T⁻¹] →+* F), b.comp C = β ∧
      γ.comp i = α ∧ γ.comp j = (algebraMap R F).comp b) := by
  by_cases hz : α X = 0
  · obtain ⟨a, ha, hca⟩ := polynomialChart_extension (AlgEquiv.refl : K[X] ≃ₐ[K] K[X])
      α β hc 0 (by simpa using hz.symm)
    exact Or.inl ⟨a, hca, ha⟩
  rcases valuation_coordinate_or_inverse (R := R) (α X) with ⟨r, hr⟩ | ⟨r, hr⟩
  · obtain ⟨a, ha, hca⟩ := polynomialChart_extension (AlgEquiv.refl : K[X] ≃ₐ[K] K[X]) α β hc r hr
    exact Or.inl ⟨a, hca, ha⟩
  · letI := i.toAlgebra
    letI : IsLocalization.Away (X : K[X]) K[T;T⁻¹] := hi
    let γ : K[T;T⁻¹] →+* F := IsLocalization.Away.lift X (isUnit_iff_ne_zero.mpr hz)
    have hγ : γ.comp i = α := IsLocalization.Away.lift_comp _ _
    let δ := γ.comp j
    have hδc : δ.comp C = (algebraMap R F).comp β := by
      rw [show δ.comp C = γ.comp (j.comp C) from rfl, ← hcij, ← RingHom.comp_assoc, hγ, hc]
    have hδx : δ X = (α X)⁻¹ := by
      have hp := congrArg γ hxy
      rw [map_mul, map_one] at hp
      change γ (i X) * δ X = 1 at hp
      rw [show γ (i X) = α X from RingHom.congr_fun hγ X] at hp
      calc
        δ X = (α X)⁻¹ * (α X * δ X) := by rw [← mul_assoc, inv_mul_cancel₀ hz, one_mul]
        _ = (α X)⁻¹ := by rw [hp, mul_one]
    obtain ⟨b, hb, hcb⟩ := polynomialChart_extension (AlgEquiv.refl : K[X] ≃ₐ[K] K[X])
      δ β hδc r (hr.trans hδx.symm)
    exact Or.inr ⟨b, γ, hcb, hγ, hb.symm⟩

theorem coordinate_constants :
    (oppositeCoordinate (K := K)).comp C = laurentCoordinate.comp C := by
  ext k
  simp [oppositeCoordinate, laurentCoordinate]

theorem coordinate_product :
    oppositeCoordinate (X : K[X]) * laurentCoordinate X = 1 := by
  change LaurentPolynomial.invert (Polynomial.toLaurent (X : K[X])) *
    Polynomial.toLaurent (X : K[X]) = 1
  rw [Polynomial.toLaurent_X, LaurentPolynomial.invert_T, ← LaurentPolynomial.T_add]
  change LaurentPolynomial.T (0 : ℤ) = 1
  exact LaurentPolynomial.T_zero

theorem valuative_existence : ValuativeCriterion.Existence (structureMap (K := K)) := by
  intro S
  obtain ⟨β, hβ⟩ := Spec.map_surjective S.i₂
  rcases fieldPoint_factors_binary affine infinity covered S.i₁ with ⟨a, ha⟩ | ⟨b, hb⟩
  · obtain ⟨α, rfl⟩ := Spec.map_surjective a
    have hw : Spec.map α ≫ constants (K := K) =
        Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ Spec.map β := by
      rw [← affine_structure, ← Category.assoc, ha, S.commSq.w, hβ]
    have hc := ring_compatibility_of_spec_square C α.hom β.hom (algebraMap S.R S.K) hw
    obtain ⟨l, hl, hr⟩ := scheme_lift_of_ring_alternative C C oppositeCoordinate laurentCoordinate
      affine infinity structureMap affine_structure infinity_structure
      (pushout.condition (f := negative) (g := positive))
      α.hom β.hom (algebraMap S.R S.K)
      (reciprocal_alternative oppositeCoordinate laurentCoordinate
        oppositeCoordinate_localization coordinate_constants coordinate_product α.hom β.hom hc)
    exact ⟨⟨⟨l, hl.trans ha, hr.trans hβ⟩⟩⟩
  · obtain ⟨α, rfl⟩ := Spec.map_surjective b
    have hw : Spec.map α ≫ constants (K := K) =
        Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ Spec.map β := by
      rw [← infinity_structure, ← Category.assoc, hb, S.commSq.w, hβ]
    have hc := ring_compatibility_of_spec_square C α.hom β.hom (algebraMap S.R S.K) hw
    obtain ⟨l, hl, hr⟩ := scheme_lift_of_ring_alternative C C laurentCoordinate oppositeCoordinate
      infinity affine structureMap infinity_structure affine_structure
      (pushout.condition (f := negative) (g := positive)).symm
      α.hom β.hom (algebraMap S.R S.K)
      (reciprocal_alternative laurentCoordinate oppositeCoordinate
        laurentCoordinate_localization coordinate_constants.symm
        (by rw [mul_comm]; exact coordinate_product) α.hom β.hom hc)
    exact ⟨⟨⟨l, hl.trans hb, hr.trans hβ⟩⟩⟩

instance structureMap_proper : IsProper (structureMap (K := K)) :=
  IsProper.of_valuativeCriterion _
    (ValuativeCriterion.iff.mpr ⟨valuative_existence, IsSeparated.valuativeCriterion _⟩)

end Suzuki.OriginalAiryReciprocalBase
