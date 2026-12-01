/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGeometricSpecialization
import Ladic.AffineLineBaseChange

/-! Base change a proper completion of the descended Suzuki affine cover
from the common chart field. Every field automorphism fixing that field
acts on the resulting proper pair and has the affine tensor action. -/
noncomputable section
namespace Suzuki
open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory CategoryTheory.Limits Polynomial Ladic
open Katz.GaussChartSpecialization
open scoped TensorProduct
set_option backward.defeqAttrib.useBackward true
set_option autoImplicit false

variable (n : ℕ) {Ω : Type} [Field Ω] [Algebra (OuterChartField n) Ω]
local notation "M" => OuterChartField n
local notation "MA" => OuterOriginalAlgebra n
local notation "GeoA" => OuterGeometricAlgebra n Ω
local instance : Algebra M[X] (Polynomial Ω) :=
  (Polynomial.mapRingHom (algebraMap M Ω)).toAlgebra

private abbrev outerFieldBase : Spec (.of Ω) ⟶ Spec (.of M) :=
  Spec.map (CommRingCat.ofHom (algebraMap M Ω))

private abbrev outerTensorProjection : Spec (.of GeoA) ⟶ Spec (.of MA) :=
  Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := M[X])
    (A := Polynomial Ω) (B := MA)).toRingHom)

abbrev outerGeometricAffineStructure : Spec (.of GeoA) ⟶ Spec (.of Ω) :=
  Spec.map (CommRingCat.ofHom ((algebraMap (Polynomial Ω) GeoA).comp Polynomial.C))

abbrev outerAffineStructure : Spec (.of MA) ⟶ Spec (.of M) :=
  Spec.map (CommRingCat.ofHom ((algebraMap M[X] MA).comp Polynomial.C))

theorem outerAffineStructure_finiteType : LocallyOfFiniteType (outerAffineStructure n) := by
  apply HasRingHomProperty.Spec_iff.mpr
  change ((algebraMap M[X] MA).comp Polynomial.C).FiniteType
  apply RingHom.FiniteType.comp
  · exact RingHom.finiteType_algebraMap.mpr inferInstance
  · change (algebraMap M M[X]).FiniteType
    exact RingHom.finiteType_algebraMap.mpr inferInstance

/-- The field case of Nagata compactification for a separated finite-type
scheme. Use the same proper model before every geometric scalar extension. -/
def NagataCompactificationOverField : Prop :=
  ∀ {K : Type} [Field K] {U : Scheme} (f : U ⟶ Spec (.of K))
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f],
    ∃ (P : Scheme) (j : U ⟶ P) (p : P ⟶ Spec (.of K)),
      IsOpenImmersion j ∧ IsProper p ∧ j ≫ p = f

theorem outerAffineStructure_compactification (nagata : NagataCompactificationOverField) :
    ∃ (P : Scheme) (j : Spec (.of MA) ⟶ P) (p : P ⟶ Spec (.of M)),
      IsOpenImmersion j ∧ IsProper p ∧ j ≫ p = outerAffineStructure n := by
  letI := outerAffineStructure_finiteType n
  exact nagata (outerAffineStructure n)

private theorem outerAffineCartesian :
    IsPullback (outerTensorProjection n (Ω := Ω)) (outerGeometricAffineStructure n)
      (outerAffineStructure n) (outerFieldBase n) := by
  have tensor : IsPullback (outerTensorProjection n (Ω := Ω))
      (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial Ω) GeoA)))
      (Spec.map (CommRingCat.ofHom (algebraMap M[X] MA)))
      (Spec.map (CommRingCat.ofHom (algebraMap M[X] (Polynomial Ω)))) :=
    (isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_tensorProduct M[X] (Polynomial Ω) MA)).flip
  have hs := tensor.paste_vert (affineLineBaseChange_isPullback (algebraMap M Ω))
  have hΩ : outerGeometricAffineStructure n =
      Spec.map (CommRingCat.ofHom (algebraMap (Polynomial Ω) GeoA)) ≫
        Spec.map (CommRingCat.ofHom (Polynomial.C : Ω →+* Polynomial Ω)) :=
    Spec.map_comp (CommRingCat.ofHom (Polynomial.C : Ω →+* Polynomial Ω))
      (CommRingCat.ofHom (algebraMap (Polynomial Ω) GeoA))
  have hM : outerAffineStructure n = Spec.map (CommRingCat.ofHom (algebraMap M[X] MA)) ≫
      Spec.map (CommRingCat.ofHom (Polynomial.C : M →+* M[X])) :=
    Spec.map_comp (CommRingCat.ofHom (Polynomial.C : M →+* M[X]))
      (CommRingCat.ofHom (algebraMap M[X] MA))
  rw [hΩ, hM]
  exact hs

variable {P : Scheme} (p : P ⟶ Spec (.of (OuterChartField n)))
abbrev OuterGeometricProper : Scheme := pullback (C := Scheme) p (outerFieldBase n (Ω := Ω))

abbrev outerGeometricProperStructure : OuterGeometricProper n (Ω := Ω) p ⟶ Spec (.of Ω) :=
  pullback.snd _ _

instance outerGeometricProperStructure_isProper [IsProper p] :
    IsProper (outerGeometricProperStructure n (Ω := Ω) p) := inferInstance

variable (j : Spec (.of (OuterOriginalAlgebra n)) ⟶ P) (hOver : j ≫ p = outerAffineStructure n)

def outerGeometricProperOpen : Spec (.of GeoA) ⟶ OuterGeometricProper n (Ω := Ω) p :=
  pullback.lift (outerTensorProjection n ≫ j) (outerGeometricAffineStructure n)
    (by rw [Category.assoc, hOver, (outerAffineCartesian n).w])

theorem outerGeometricProperOpen_over :
    outerGeometricProperOpen n p j hOver ≫ outerGeometricProperStructure n (Ω := Ω) p =
      outerGeometricAffineStructure n := pullback.lift_snd _ _ _

theorem outerGeometricProperOpen_cartesian :
    IsPullback (outerGeometricProperOpen n p j hOver) (outerTensorProjection n (Ω := Ω))
      (pullback.fst p (outerFieldBase n (Ω := Ω))) j := by
  apply IsPullback.of_right
    (h₁₂ := outerGeometricProperStructure n (Ω := Ω) p) (h₂₂ := p)
    (v₁₃ := outerFieldBase n)
  · rw [outerGeometricProperOpen_over, hOver]
    exact (outerAffineCartesian n).flip
  · exact pullback.lift_fst _ _ _
  · exact (IsPullback.of_hasPullback p (outerFieldBase n)).flip

instance outerGeometricProperOpen_isOpenImmersion [IsOpenImmersion j] :
    IsOpenImmersion (outerGeometricProperOpen n p j hOver (Ω := Ω)) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (outerGeometricProperOpen_cartesian n p j hOver).flip inferInstance

variable (σ : Ω ≃ₐ[OuterChartField n] Ω)

abbrev outerGeometricFieldIso : Spec (.of Ω) ≅ Spec (.of Ω) :=
  Scheme.Spec.mapIso σ.toRingEquiv.toCommRingCatIso.op

private theorem outerGeometricFieldIso_over :
    (outerGeometricFieldIso n σ).hom ≫ outerFieldBase n = outerFieldBase n := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext σ.toAlgHom.comp_algebraMap)

private def outerProperForward : OuterGeometricProper n (Ω := Ω) p ⟶
    OuterGeometricProper n (Ω := Ω) p :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ (outerGeometricFieldIso n σ).hom)
    (by rw [Category.assoc, outerGeometricFieldIso_over, pullback.condition])

private theorem outerProperForward_inverse :
    outerProperForward n p σ ≫ outerProperForward n p σ.symm = 𝟙 _ := by
  apply pullback.hom_ext
  · dsimp only [outerProperForward]
    rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.id_comp]
  · have hi : (outerGeometricFieldIso n σ).hom ≫ (outerGeometricFieldIso n σ.symm).hom = 𝟙 _ :=
      (outerGeometricFieldIso n σ).hom_inv_id
    simp only [outerProperForward, Category.assoc, pullback.lift_snd, Category.id_comp,
      pullback.lift_snd_assoc, hi]
    exact Category.comp_id _

def outerGeometricProperAut : OuterGeometricProper n (Ω := Ω) p ≅ OuterGeometricProper n (Ω := Ω) p :=
  ⟨outerProperForward n p σ, outerProperForward n p σ.symm,
    outerProperForward_inverse n p σ, outerProperForward_inverse n p σ.symm⟩

theorem outerGeometricProperAut_over :
    (outerGeometricProperAut n p σ).hom ≫ outerGeometricProperStructure n (Ω := Ω) p =
      outerGeometricProperStructure n (Ω := Ω) p ≫ (outerGeometricFieldIso n σ).hom :=
  pullback.lift_snd _ _ _

private abbrev ambientAut : GeoA ≃+* GeoA :=
  outerGeometricAmbientAut n σ.toRingEquiv σ.commutes

/-- The geometric coefficient action fixes every affine function defined
over the common chart field. -/
theorem outerGeometricAmbientAut_fixesModel
    (n : ℕ) {Ω : Type} [Field Ω] [Algebra (OuterChartField n) Ω]
    (σ : Ω ≃+* Ω) (fixes : ∀ x, σ (algebraMap (OuterChartField n) Ω x) =
      algebraMap (OuterChartField n) Ω x) :
    letI : Algebra (OuterChartField n)[X] (Polynomial Ω) :=
      (Polynomial.mapRingHom (algebraMap (OuterChartField n) Ω)).toAlgebra
    ∀ x : OuterOriginalAlgebra n,
      outerGeometricAmbientAut n σ fixes (1 ⊗ₜ[(OuterChartField n)[X]] x) =
        1 ⊗ₜ[(OuterChartField n)[X]] x := by
  letI : Algebra (OuterChartField n)[X] (Polynomial Ω) :=
    (Polynomial.mapRingHom (algebraMap (OuterChartField n) Ω)).toAlgebra
  intro x
  simp [outerGeometricAmbientAut, tensorCoefficientAut]

private theorem outerAffineAut_projection :
    Spec.map (CommRingCat.ofHom (ambientAut n σ).toRingHom) ≫ outerTensorProjection n =
      outerTensorProjection n := by
  rw [outerTensorProjection, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext
    (outerGeometricAmbientAut_fixesModel n σ.toRingEquiv σ.commutes)))

private theorem outerAffineAut_structure :
    Spec.map (CommRingCat.ofHom (ambientAut n σ).toRingHom) ≫ outerGeometricAffineStructure n =
      outerGeometricAffineStructure n ≫ (outerGeometricFieldIso n σ).hom := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change ambientAut n σ (C x ⊗ₜ[M[X]] (1 : MA)) = C (σ x) ⊗ₜ[M[X]] (1 : MA)
  simp [ambientAut, outerGeometricAmbientAut, tensorCoefficientAut]
  change (C x).map σ.toRingHom ⊗ₜ[M[X]] (1 : MA) = C (σ x) ⊗ₜ[M[X]] (1 : MA)
  rw [Polynomial.map_C]
  rfl

theorem outerGeometricProperAut_openSquare :
    Spec.map (CommRingCat.ofHom (ambientAut n σ).toRingHom) ≫
        outerGeometricProperOpen n p j hOver =
      outerGeometricProperOpen n p j hOver ≫ (outerGeometricProperAut n p σ).hom := by
  apply pullback.hom_ext
  · simp only [Category.assoc, outerGeometricProperOpen, outerGeometricProperAut,
      outerProperForward, pullback.lift_fst]
    rw [← Category.assoc, outerAffineAut_projection]
  · simp only [Category.assoc, outerGeometricProperOpen, outerGeometricProperAut,
      outerProperForward, pullback.lift_snd, pullback.lift_snd_assoc]
    exact outerAffineAut_structure n σ

def outerGeometricProperPairAut : CompactPairAut (outerGeometricProperOpen n p j hOver (Ω := Ω)) :=
  ⟨Scheme.Spec.mapIso (ambientAut n σ).toCommRingCatIso.op, outerGeometricProperAut n p σ,
    outerGeometricProperAut_openSquare n p j hOver σ⟩

theorem outerGeometricProperPairAut_affine :
    (outerGeometricProperPairAut n p j hOver σ).affine.hom =
      Spec.map (CommRingCat.ofHom (outerGeometricAmbientAut n σ.toRingEquiv σ.commutes).toRingHom) :=
  rfl

end Suzuki
