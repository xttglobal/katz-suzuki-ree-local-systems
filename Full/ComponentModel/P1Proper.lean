/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ASModel
import Ree.ReeCurveProper

/-! # `ℙ¹_O → Spec O` is proper, for any commutative ring `O`

The ring-generic version of `Ree.InfinityChart.RationalBase.structureMap_proper`: separated
through the closed diagonal pairing `O[Z] ⊗[O] O[w] ↠ O[T,T⁻¹]` on the overlap, of finite type
and quasi-compact chartwise, and universally closed by the valuative criterion (in a valuation
ring the coordinate or its inverse is integral).
-/
noncomputable section
namespace Katz.ComponentModel
open Polynomial Ladic CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct LaurentPolynomial
set_option autoImplicit false

variable (O : Type) [CommRing O]

instance P1.constants_finiteType : LocallyOfFiniteType (P1.constants O) :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)

instance P1.structure_finiteType : LocallyOfFiniteType (P1.structure O) := by
  apply property_of_binary_source (@LocallyOfFiniteType) (P1.affine O) (P1.infinity O)
    (P1.covered O)
  · rw [P1.affine_structure]; infer_instance
  · rw [P1.infinity_structure]; infer_instance

instance P1.compact : CompactSpace (P1 O) :=
  compactSpace_of_binaryCover (P1.affine O) (P1.infinity O) (P1.covered O)

instance P1.structure_quasiCompact : QuasiCompact (P1.structure O) := by
  infer_instance

/-- `Z ↦ T⁻¹` as an `O`-algebra map. -/
def P1.negativeAlg : O[X] →ₐ[O] O[T;T⁻¹] :=
  { asOpposite O with commutes' := fun k => by simp [asOpposite] }

/-- `w ↦ T` as an `O`-algebra map. -/
def P1.positiveAlg : O[X] →ₐ[O] O[T;T⁻¹] :=
  { asLaurent O with commutes' := fun k => by simp [asLaurent] }

/-- `O[Z] ⊗[O] O[w] → O[T,T⁻¹]`, `Z ⊗ w ↦ T⁻¹ T`. -/
def P1.tensorToOverlap : O[X] ⊗[O] O[X] →ₐ[O] O[T;T⁻¹] :=
  Algebra.TensorProduct.lift (P1.negativeAlg O) (P1.positiveAlg O) (fun _ _ => Commute.all _ _)

theorem P1.tensorToOverlap_surjective : Function.Surjective (P1.tensorToOverlap O) := by
  intro f
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    exact ⟨a + b, map_add _ _ _⟩
  | C_mul_T n a =>
    rcases le_total 0 n with hn | hn
    · refine ⟨(C a : O[X]) ⊗ₜ[O] (X ^ n.toNat : O[X]), ?_⟩
      change P1.negativeAlg O (C a) * P1.positiveAlg O (X ^ n.toNat) = _
      simp only [P1.negativeAlg, P1.positiveAlg, AlgHom.coe_mk, asOpposite, asLaurent,
        coe_eval₂RingHom, eval₂_C, eval₂_pow, eval₂_X, LaurentPolynomial.T_pow,
        mul_one, Int.toNat_of_nonneg hn]
    · refine ⟨(C a * X ^ (-n).toNat : O[X]) ⊗ₜ[O] 1, ?_⟩
      change P1.negativeAlg O (C a * X ^ (-n).toNat) * P1.positiveAlg O 1 = _
      simp only [map_one, mul_one, P1.negativeAlg, AlgHom.coe_mk, asOpposite,
        coe_eval₂RingHom, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, LaurentPolynomial.T_pow]
      congr 2
      rw [Int.toNat_of_nonneg (neg_nonneg.mpr hn)]
      ring

/-- The overlap into `ℙ¹ ×_O ℙ¹`'s mixed chart `Spec O[Z] ×_O Spec O[w]`. -/
def P1.pairing : Spec (.of O[T;T⁻¹]) ⟶ pullback (P1.constants O) (P1.constants O) :=
  Spec.map (CommRingCat.ofHom (P1.tensorToOverlap O).toRingHom) ≫
    (pullbackSpecIso O O[X] O[X]).inv

theorem P1.pairing_fst : P1.pairing O ≫ pullback.fst _ _ = P1.negative O := by
  change (Spec.map (CommRingCat.ofHom (P1.tensorToOverlap O).toRingHom) ≫
    (pullbackSpecIso O (O[X]) (O[X])).inv) ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (asOpposite O))
  rw [Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro q
  change P1.tensorToOverlap O (q ⊗ₜ[O] (1 : O[X])) = asOpposite O q
  simp [P1.tensorToOverlap, Algebra.TensorProduct.lift_tmul, P1.negativeAlg]

theorem P1.pairing_snd : P1.pairing O ≫ pullback.snd _ _ = P1.positive O := by
  change (Spec.map (CommRingCat.ofHom (P1.tensorToOverlap O).toRingHom) ≫
    (pullbackSpecIso O (O[X]) (O[X])).inv) ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (asLaurent O))
  rw [Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro q
  change P1.tensorToOverlap O ((1 : O[X]) ⊗ₜ[O] q) = asLaurent O q
  simp [P1.tensorToOverlap, Algebra.TensorProduct.lift_tmul, P1.positiveAlg]

instance P1.pairing_closed : IsClosedImmersion (P1.pairing O) := by
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (P1.tensorToOverlap O).toRingHom)) :=
    IsClosedImmersion.spec_of_surjective _ (P1.tensorToOverlap_surjective O)
  exact (MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) _
    (pullbackSpecIso O O[X] O[X]).inv).mpr this

theorem P1.mixed_closed :
    IsClosedImmersion (pullback.mapDesc (P1.affine O) (P1.infinity O) (P1.structure O)) := by
  have H := binaryGluing_isPullback (P1.negative O) (P1.positive O)
  let e := pullback.congrHom (P1.affine_structure O) (P1.infinity_structure O)
  apply (MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion)
    H.isoPullback.hom _).mp
  apply (MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) _ e.hom).mp
  have he : H.isoPullback.hom ≫ pullback.mapDesc (P1.affine O) (P1.infinity O) (P1.structure O) ≫
      e.hom = P1.pairing O := by
    apply pullback.hom_ext
    · simp [e, P1.pairing_fst, pullback.mapDesc, pullback.map, pullback.lift_fst]
      change H.isoPullback.hom ≫ (pullback.lift
        (pullback.fst (P1.affine O) (P1.infinity O))
        (pullback.snd (P1.affine O) (P1.infinity O)) _ ≫ pullback.fst _ _) = _
      rw [pullback.lift_fst]
      exact H.isoPullback_hom_fst
    · simp [e, P1.pairing_snd, pullback.mapDesc, pullback.map, pullback.lift_snd]
      change H.isoPullback.hom ≫ (pullback.lift
        (pullback.fst (P1.affine O) (P1.infinity O))
        (pullback.snd (P1.affine O) (P1.infinity O)) _ ≫ pullback.snd _ _) = _
      rw [pullback.lift_snd]
      exact H.isoPullback_hom_snd
  simpa only [Category.assoc, he] using P1.pairing_closed O

instance P1.structure_separated : IsSeparated (P1.structure O) := by
  letI : IsSeparated (P1.affine O ≫ P1.structure O) := by
    rw [P1.affine_structure]
    exact inferInstanceAs (IsSeparated (Spec.map (CommRingCat.ofHom (C : O →+* O[X]))))
  letI : IsSeparated (P1.infinity O ≫ P1.structure O) := by
    rw [P1.infinity_structure]
    exact inferInstanceAs (IsSeparated (Spec.map (CommRingCat.ofHom (C : O →+* O[X]))))
  exact separated_of_binaryCover (P1.affine O) (P1.infinity O) (P1.covered O) (P1.structure O)
    (P1.mixed_closed O)

variable {O} in
theorem P1.reciprocal_alternative
    {R F : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    [Field F] [Algebra R F] [IsFractionRing R F]
    (i j : O[X] →+* O[T;T⁻¹])
    (hi : letI := i.toAlgebra; IsLocalization.Away (X : O[X]) O[T;T⁻¹])
    (hcij : i.comp C = j.comp C) (hxy : i X * j X = 1)
    (α : O[X] →+* F) (β : O →+* R)
    (hc : α.comp C = (algebraMap R F).comp β) :
    (∃ a : O[X] →+* R, a.comp C = β ∧ (algebraMap R F).comp a = α) ∨
    (∃ (b : O[X] →+* R) (γ : O[T;T⁻¹] →+* F), b.comp C = β ∧
      γ.comp i = α ∧ γ.comp j = (algebraMap R F).comp b) := by
  by_cases hz : α X = 0
  · obtain ⟨a, ha, hca⟩ := polynomialChart_extension (AlgEquiv.refl : O[X] ≃ₐ[O] O[X])
      α β hc 0 (by simpa using hz.symm)
    exact Or.inl ⟨a, hca, ha⟩
  rcases valuation_coordinate_or_inverse (R := R) (α X) with ⟨r, hr⟩ | ⟨r, hr⟩
  · obtain ⟨a, ha, hca⟩ :=
      polynomialChart_extension (AlgEquiv.refl : O[X] ≃ₐ[O] O[X]) α β hc r hr
    exact Or.inl ⟨a, hca, ha⟩
  · letI := i.toAlgebra
    letI : IsLocalization.Away (X : O[X]) O[T;T⁻¹] := hi
    let γ : O[T;T⁻¹] →+* F := IsLocalization.Away.lift X (isUnit_iff_ne_zero.mpr hz)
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
    obtain ⟨b, hb, hcb⟩ := polynomialChart_extension (AlgEquiv.refl : O[X] ≃ₐ[O] O[X])
      δ β hδc r (hr.trans hδx.symm)
    exact Or.inr ⟨b, γ, hcb, hγ, hb.symm⟩

theorem P1.coordinate_constants : (asOpposite O).comp C = (asLaurent O).comp C := by
  ext k
  simp [asOpposite, asLaurent]

theorem P1.coordinate_product : asOpposite O (X : O[X]) * asLaurent O X = 1 := by
  simp only [asOpposite, asLaurent, coe_eval₂RingHom, eval₂_X, ← LaurentPolynomial.T_add]
  norm_num [LaurentPolynomial.T_zero]

theorem P1.valuative_existence : ValuativeCriterion.Existence (P1.structure O) := by
  intro S
  obtain ⟨β, hβ⟩ := Spec.map_surjective S.i₂
  rcases fieldPoint_factors_binary (P1.affine O) (P1.infinity O) (P1.covered O) S.i₁ with
    ⟨a, ha⟩ | ⟨b, hb⟩
  · obtain ⟨α, rfl⟩ := Spec.map_surjective a
    have hw : Spec.map α ≫ P1.constants O =
        Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ Spec.map β := by
      rw [← P1.affine_structure, ← Category.assoc, ha, S.commSq.w, hβ]
    have hc := ring_compatibility_of_spec_square C α.hom β.hom (algebraMap S.R S.K) hw
    obtain ⟨l, hl, hr⟩ := scheme_lift_of_ring_alternative C C (asOpposite O) (asLaurent O)
      (P1.affine O) (P1.infinity O) (P1.structure O) (P1.affine_structure O)
      (P1.infinity_structure O)
      (pushout.condition (f := P1.negative O) (g := P1.positive O))
      α.hom β.hom (algebraMap S.R S.K)
      (P1.reciprocal_alternative (asOpposite O) (asLaurent O)
        (asOpposite_localization O) (P1.coordinate_constants O) (P1.coordinate_product O)
        α.hom β.hom hc)
    exact ⟨⟨⟨l, hl.trans ha, hr.trans hβ⟩⟩⟩
  · obtain ⟨α, rfl⟩ := Spec.map_surjective b
    have hw : Spec.map α ≫ P1.constants O =
        Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ Spec.map β := by
      rw [← P1.infinity_structure, ← Category.assoc, hb, S.commSq.w, hβ]
    have hc := ring_compatibility_of_spec_square C α.hom β.hom (algebraMap S.R S.K) hw
    obtain ⟨l, hl, hr⟩ := scheme_lift_of_ring_alternative C C (asLaurent O) (asOpposite O)
      (P1.infinity O) (P1.affine O) (P1.structure O) (P1.infinity_structure O)
      (P1.affine_structure O)
      (pushout.condition (f := P1.negative O) (g := P1.positive O)).symm
      α.hom β.hom (algebraMap S.R S.K)
      (P1.reciprocal_alternative (asLaurent O) (asOpposite O)
        (asLaurent_localization O) (P1.coordinate_constants O).symm
        (by rw [mul_comm]; exact P1.coordinate_product O) α.hom β.hom hc)
    exact ⟨⟨⟨l, hl.trans hb, hr.trans hβ⟩⟩⟩

/-- **`ℙ¹_O → Spec O` is proper** for every commutative ring `O`. -/
instance P1.structure_proper : IsProper (P1.structure O) :=
  IsProper.of_valuativeCriterion _
    (ValuativeCriterion.iff.mpr ⟨P1.valuative_existence O, IsSeparated.valuativeCriterion _⟩)

end Katz.ComponentModel

#print axioms Katz.ComponentModel.P1.structure_proper
