/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.GrossWildAffineCoordinates
public import Ree.GrossMarkedOrbitFixedLocus

/-! The regular affine action agrees with the full Ree action on the
proper curve. Nonidentity wild fixed loci miss this entire chart. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

def infinityGenericPoint (n : ℕ) : Spec (.of (embeddedField n)) ⟶ infinityChart n :=
  Spec.map (CommRingCat.ofHom (infinityNormalization n).val.toRingHom)

theorem infinityToGlued_generic (n : ℕ) :
    infinityGenericPoint n ≫ infinityToGlued n = equationGenericPoint n := by
  have hA : Spec.map (CommRingCat.ofHom (affineNormalization n).val.toRingHom) ≫
      affineToGlued n = equationGenericPoint n := by
    have he := localToGlued_generic n
    change (Spec.map _ ≫ (Spec.map _ ≫ affineToGlued n)) = _ at he
    rw [← Category.assoc, ← Spec.map_comp] at he
    exact he
  let o : Spec (.of (embeddedField n)) ⟶ overlapScheme n :=
    Spec.map (CommRingCat.ofHom (overlapNormalization n).val.toRingHom)
  have h₁ : o ≫ overlapToInfinity n = infinityGenericPoint n := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    rfl
  have h₂ : o ≫ overlapToAffine n =
      Spec.map (CommRingCat.ofHom (affineNormalization n).val.toRingHom) := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    rfl
  exact (congrArg (fun k => k ≫ infinityToGlued n) h₁.symm).trans
    ((Category.assoc _ _ _).trans
      ((congrArg (fun k => o ≫ k)
        (pushout.condition (f := overlapToAffine n) (g := overlapToInfinity n)).symm).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (fun k => k ≫ affineToGlued n) h₂).trans hA))))

def infinitySchemeAutomorphism (n : ℕ)
    (τ : embeddedField n ≃ₐ[Base n] embeddedField n) : infinityChart n ≅ infinityChart n :=
  Scheme.Spec.mapIso (infinityIntegralAutomorphism n τ).toRingEquiv.toCommRingCatIso.op

theorem infinitySchemeAutomorphism_generic (n : ℕ)
    (τ : embeddedField n ≃ₐ[Base n] embeddedField n) :
    infinityGenericPoint n ≫ (infinitySchemeAutomorphism n τ).hom =
      Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ infinityGenericPoint n := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp]
  rfl

theorem curveGaloisAutomorphism_infinity (n : ℕ)
    (τ : embeddedField n ≃ₐ[Base n] embeddedField n) :
    infinityToGlued n ≫ (curveGaloisAutomorphism n τ).hom =
      (infinitySchemeAutomorphism n τ).hom ≫ infinityToGlued n := by
  apply Ladic.hom_eq_of_injective_specMap
    (R := .of (infinityNormalization n)) (S := .of (embeddedField n))
    (CommRingCat.ofHom (infinityNormalization n).val.toRingHom) Subtype.val_injective
  change infinityGenericPoint n ≫ (_ ≫ _) = infinityGenericPoint n ≫ (_ ≫ _)
  rw [← Category.assoc, infinityToGlued_generic, equationGenericPoint_equivariant,
    ← Category.assoc, infinitySchemeAutomorphism_generic, Category.assoc,
    infinityToGlued_generic]

theorem matrixCurveAction_wild_infinity (n : ℕ) (a : ThreeGroup n (ReeField n)) :
    infinityToGlued n ≫ (matrixCurveAction n (reeWildMatrix n a)).hom =
      Spec.map (CommRingCat.ofHom (infinityWildAutomorphism n a).toRingHom) ≫
        infinityToGlued n := by
  change infinityToGlued n ≫ (matrixCurveAction n (matrixGroupBorel n (borelWild n a))).hom = _
  rw [matrixCurveAction_borel]
  exact curveGaloisAutomorphism_infinity n ((borelGaloisEquiv n (borelWild n a))⁻¹)

theorem infinityWild_no_fixed_fieldPoint (n : ℕ) (a : ThreeGroup n (ReeField n))
    {K : Type} [Field K] (p : Spec (.of K) ⟶ infinityChart n)
    (he : (p ≫ infinityToGlued n) ≫ (matrixCurveAction n (reeWildMatrix n a)).hom =
      p ≫ infinityToGlued n) : a = 1 := by
  let σ : infinityChart n ⟶ infinityChart n :=
    Spec.map (CommRingCat.ofHom (infinityWildAutomorphism n a).toRingHom)
  have he' : p ≫ σ = p := (cancel_mono (infinityToGlued n)).mp
    ((Category.assoc p σ (infinityToGlued n)).trans
      ((congrArg (fun k => p ≫ k) (matrixCurveAction_wild_infinity n a).symm).trans
        ((Category.assoc p (infinityToGlued n)
          (matrixCurveAction n (reeWildMatrix n a)).hom).symm.trans he)))
  obtain ⟨χ, rfl⟩ := Spec.map_surjective p
  have he'' : Spec.map (CommRingCat.ofHom (infinityWildAutomorphism n a).toRingHom ≫ χ) =
      Spec.map χ := (Spec.map_comp _ _).trans he'
  exact infinityWildAutomorphism_no_fixed_character n a χ.hom
    (congrArg CommRingCat.Hom.hom (Spec.map_injective he''))

theorem reeWild_fixedLocus_disjoint_infinity (n : ℕ)
    (a : ThreeGroup n (ReeField n)) (ha : a ≠ 1) :
    Disjoint (reeFixedLocus n (reeWildMatrix n a)) (Set.range (infinityToGlued n)) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨w, rfl⟩ hz
  let T := reeFixedScheme n (reeWildMatrix n a)
  let K := T.residueField w
  let q : Spec (.of K) ⟶ gluedScheme n :=
    T.fromSpecResidueField w ≫ reeFixedInclusion n (reeWildMatrix n a)
  have hr : Set.range q ⊆ Set.range (infinityToGlued n) := by
    rintro _ ⟨x, rfl⟩
    change reeFixedInclusion n (reeWildMatrix n a) (T.fromSpecResidueField w x) ∈ _
    rw [Scheme.fromSpecResidueField_apply]
    exact hz
  let p := IsOpenImmersion.lift (infinityToGlued n) q hr
  have hp : p ≫ infinityToGlued n = q := IsOpenImmersion.lift_fac _ _ _
  apply ha (infinityWild_no_fixed_fieldPoint n a p ?_)
  rw [hp]
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun k => T.fromSpecResidueField w ≫ k)
      (equalizer.condition (matrixCurveAction n (reeWildMatrix n a)).hom
        (𝟙 (gluedScheme n)))).trans (by simp only [Category.comp_id]; rfl))

end Ree.RationalEquationField
