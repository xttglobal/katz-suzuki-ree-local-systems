/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ActualMarkedGmRadicialClosure
public import Ladic.SchemeGenericAutomorphism

/-! The relative-q geometric point is the original equation-cover generic
point in the retained marked global quotient coordinate. This identity
compares the field maps, rather than their RatFunc carriers. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry TopologicalSpace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

local instance actualFreeSourceGenericBasepointNonempty (n : ℕ) :
    Nonempty (reeFreeSourceOpen n).toScheme :=
  ⟨⟨genericPoint (gluedScheme n), by
    change reeQuotientCurve n (genericPoint (gluedScheme n)) ∈ reeFreeBaseOpen n
    rw [reeQuotientCurve_genericPoint]
    exact reeFixedImageSet_generic_notMem n⟩⟩

private theorem genericFieldPoint_comp {X Y : Scheme} [IsIntegral X] [IsIntegral Y]
    {E Ω : Type} [Field E] [Field Ω] (e : X.functionField ≃+* E)
    (j : E →+* Ω) (f : X ⟶ Y) (hf : f (genericPoint X) = genericPoint Y) :
    (Spec.map (CommRingCat.ofHom j) ≫ Spec.map (CommRingCat.ofHom e.toRingHom) ≫
      X.fromSpecStalk (genericPoint X)) ≫ f =
      Spec.map (CommRingCat.ofHom
        (j.comp (e.toRingHom.comp (functionFieldMap f hf)))) ≫
          Y.fromSpecStalk (genericPoint Y) := by
  rw [Category.assoc, Category.assoc, ← functionFieldMap_fromSpecStalk f hf]
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  rfl

private theorem specFractionFieldGenericPoint (R : CommRingCat) [IsDomain R]
    (F : Type) [Field F] [Algebra R F] [IsFractionRing R F] :
    Spec.map (CommRingCat.ofHom (algebraMap R F)) =
      Spec.map (CommRingCat.ofHom (specFractionFieldEquiv R F).toRingHom) ≫
        (Spec R).fromSpecStalk (genericPoint (Spec R)) := by
  rw [Spec.fromSpecStalk_eq']
  change Spec.map (CommRingCat.ofHom (algebraMap R F)) =
    Spec.map (CommRingCat.ofHom (specFractionFieldEquiv R F).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (Spec R).functionField))
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change algebraMap R F x = specFractionFieldEquiv R F
    (algebraMap R (Spec R).functionField x)
  exact (IsFractionRing.ringEquivOfRingEquiv_algebraMap
    (K := (Spec R).functionField) (L := F) (RingEquiv.refl R) x).symm

theorem reeStandardGmCanonicalGenericPoint_functionField (n : ℕ) :
    reeStandardGmCanonicalGenericPoint n =
      Spec.map (CommRingCat.ofHom (reeStandardGmFunctionFieldEquiv n).toRingHom) ≫
        (actualGm n).fromSpecStalk (genericPoint (actualGm n)) := by
  letI : Algebra (LaurentPolynomial (LaurentTower.Constants n))
      (RatFunc (LaurentTower.Constants n)) :=
    (laurentRationalEmbedding (LaurentTower.Constants n)).toRingHom.toAlgebra
  letI : IsFractionRing (LaurentPolynomial (LaurentTower.Constants n))
      (RatFunc (LaurentTower.Constants n)) :=
    laurentRationalEmbedding_isFractionRing (LaurentTower.Constants n)
  exact specFractionFieldGenericPoint (.of (LaurentPolynomial (LaurentTower.Constants n)))
    (RatFunc (LaurentTower.Constants n))

def reeFreeSourceNativeGenericPoint (n : ℕ) :
    Spec (.of (reeGenericClosure n)) ⟶ (reeFreeSourceOpen n).toScheme :=
  Spec.map (CommRingCat.ofHom (algebraMap (embeddedField n) (reeGenericClosure n))) ≫
    Spec.map (CommRingCat.ofHom (reeFreeSourceEquationFunctionFieldEquiv n).toRingHom) ≫
      (reeFreeSourceOpen n).toScheme.fromSpecStalk
        (genericPoint (reeFreeSourceOpen n).toScheme)

theorem reeFreeSourceNativeGenericPoint_eq (n : ℕ) :
    reeFreeSourceNativeGenericPoint n = reeFreeGenericPoint n := by
  apply (cancel_mono (reeFreeSourceOpen n).ι).mp
  rw [reeFreeGenericPoint_fac]
  change (Spec.map (CommRingCat.ofHom (algebraMap (embeddedField n) (reeGenericClosure n))) ≫
    Spec.map (CommRingCat.ofHom (reeFreeSourceEquationFunctionFieldEquiv n).toRingHom) ≫
      (reeFreeSourceOpen n).toScheme.fromSpecStalk
        (genericPoint (reeFreeSourceOpen n).toScheme)) ≫ (reeFreeSourceOpen n).ι = _
  rw [genericFieldPoint_comp _ _ _ (genericPoint_eq_of_isOpenImmersion _)]
  change Spec.map (CommRingCat.ofHom _) ≫
    (gluedScheme n).fromSpecStalk (genericPoint (gluedScheme n)) =
      Spec.map (CommRingCat.ofHom (algebraMap (embeddedField n) (reeGenericClosure n))) ≫
        Spec.map (CommRingCat.ofHom (equationFunctionFieldEquiv n).toRingHom) ≫
          (gluedScheme n).fromSpecStalk (genericPoint (gluedScheme n))
  rw [← Category.assoc, ← Spec.map_comp]
  apply congrArg (fun φ => Spec.map (CommRingCat.ofHom φ) ≫
    (gluedScheme n).fromSpecStalk (genericPoint (gluedScheme n)))
  apply RingHom.ext
  intro x
  change algebraMap (embeddedField n) (reeGenericClosure n)
    (equationFunctionFieldEquiv n
      ((functionFieldEquivOfOpenImmersion (reeFreeSourceOpen n).ι).symm
        (functionFieldMap (reeFreeSourceOpen n).ι _ x))) = _
  rw [functionFieldMap_open]
  change algebraMap (embeddedField n) (reeGenericClosure n)
    (equationFunctionFieldEquiv n
      ((functionFieldEquivOfOpenImmersion (reeFreeSourceOpen n).ι).symm
        (functionFieldEquivOfOpenImmersion (reeFreeSourceOpen n).ι x))) =
      algebraMap (embeddedField n) (reeGenericClosure n) (equationFunctionFieldEquiv n x)
  rw [RingEquiv.symm_apply_apply]

theorem reeMarkedRationalGmGeometricPoint_original_cover {n : ℕ} (hn : 1 ≤ n) :
    reeMarkedRationalGmGeometricPoint hn =
      reeFreeGenericPoint n ≫ reeActualMarkedGmCover hn := by
  rw [← reeFreeSourceNativeGenericPoint_eq, reeFreeSourceNativeGenericPoint,
    genericFieldPoint_comp _ _ _ (reeActualMarkedGmCover_genericPoint hn),
    reeMarkedRationalGmGeometricPoint, reeStandardGmCanonicalGenericPoint_functionField,
    ← Category.assoc, ← Spec.map_comp]
  apply congrArg (fun φ => Spec.map (CommRingCat.ofHom φ) ≫
    (actualGm n).fromSpecStalk (genericPoint (actualGm n)))
  rw [reeMarkedGmEquationEmbedding_actual_cover]
  apply RingHom.ext
  intro x
  change algebraMap (reeInvariantField n) (reeGenericClosure n)
      (reeMarkedGmInvariantFieldEquiv hn
        ((reeStandardGmFunctionFieldEquiv n).symm (reeStandardGmFunctionFieldEquiv n x))) =
    algebraMap (embeddedField n) (reeGenericClosure n) (reeMarkedGmEquationEmbedding hn x)
  rw [RingEquiv.symm_apply_apply,
    IsScalarTower.algebraMap_apply (reeInvariantField n) (embeddedField n) (reeGenericClosure n)]
  have h := RingHom.congr_fun (reeMarkedGmEquationEmbedding_inverse_comparison hn)
    (reeMarkedGmInvariantFieldEquiv hn x)
  change reeMarkedGmEquationEmbedding hn
    ((reeMarkedGmInvariantFieldEquiv hn).symm (reeMarkedGmInvariantFieldEquiv hn x)) =
      algebraMap (reeInvariantField n) (embeddedField n) (reeMarkedGmInvariantFieldEquiv hn x) at h
  rw [RingEquiv.symm_apply_apply] at h
  exact congrArg (algebraMap (embeddedField n) (reeGenericClosure n)) h.symm

end Ree.RationalEquationField
