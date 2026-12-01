/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ActualGmRadicialGenericMap
public import Ree.ActualGmProetaleTorsor
public import Ree.ActualFullQuotientMarkedStalkValuation
public import Ladic.SchemeStalkFunctionField

/-! Keep the full quotient's scalar structure on the normalized Gm
function field. The historical Borel quotient uses different algebra
maps on several of the same rational-function carriers, so none of those
algebra instances are reused by inference here. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry TopologicalSpace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

private theorem functionFieldMap_square {X Y Z W : Scheme} [IsIntegral X]
    [IsIntegral Y] [IsIntegral Z] [IsIntegral W]
    (a : X ⟶ Z) (f : Z ⟶ W) (g : X ⟶ Y) (b : Y ⟶ W)
    (ha : a (genericPoint X) = genericPoint Z)
    (hf : f (genericPoint Z) = genericPoint W)
    (hg : g (genericPoint X) = genericPoint Y)
    (hb : b (genericPoint Y) = genericPoint W) (hsq : a ≫ f = g ≫ b) :
    (functionFieldMap a ha).comp (functionFieldMap f hf) =
      (functionFieldMap g hg).comp (functionFieldMap b hb) := by
  have h1 := functionFieldMap_comp a f ha hf
  have h2 := functionFieldMap_comp g b hg hb
  exact h1.symm.trans
    ((functionFieldMap_congr (a ≫ f) (g ≫ b) hsq _ _).trans h2)

local instance actualFreeBaseNonempty (n : ℕ) : Nonempty (reeFreeBaseOpen n).toScheme :=
  ⟨⟨genericPoint (gluedBaseScheme n), reeFixedImageSet_generic_notMem n⟩⟩

local instance actualFreeSourceNonempty (n : ℕ) : Nonempty (reeFreeSourceOpen n).toScheme :=
  ⟨⟨genericPoint (gluedScheme n), by
    change reeQuotientCurve n (genericPoint (gluedScheme n)) ∈ reeFreeBaseOpen n
    rw [reeQuotientCurve_genericPoint]
    exact reeFixedImageSet_generic_notMem n⟩⟩

def reeStandardGmFunctionFieldEquiv (n : ℕ) :
    (actualGm n).functionField ≃+* RatFunc (LaurentTower.Constants n) := by
  letI : Algebra (LaurentPolynomial (LaurentTower.Constants n))
      (RatFunc (LaurentTower.Constants n)) :=
    (laurentRationalEmbedding (LaurentTower.Constants n)).toRingHom.toAlgebra
  letI : IsFractionRing (LaurentPolynomial (LaurentTower.Constants n))
      (RatFunc (LaurentTower.Constants n)) :=
    laurentRationalEmbedding_isFractionRing (LaurentTower.Constants n)
  exact specFractionFieldEquiv (.of (LaurentPolynomial (LaurentTower.Constants n))) _

def reeMarkedGmToFullFunctionField {n : ℕ} (hn : 1 ≤ n) :
    (actualGm n).functionField ≃+* (gluedBaseScheme n).functionField :=
  (functionFieldEquivOfOpenImmersion (reeGmMarkedNormalization hn).openIso.hom).trans
    (functionFieldEquivOfOpenImmersion (reeFreeBaseOpen n).ι).symm

def reeMarkedGmInvariantFieldEquiv {n : ℕ} (hn : 1 ≤ n) :
    (actualGm n).functionField ≃+* reeInvariantField n :=
  (reeMarkedGmToFullFunctionField hn).trans (reeQuotientBaseFieldEquiv n)

def reeMarkedGmEquationEmbedding {n : ℕ} (hn : 1 ≤ n) :
    (actualGm n).functionField →+* embeddedField n :=
  (reeFullMarkedGenericEmbedding n).comp (reeMarkedGmToFullFunctionField hn).toRingHom

theorem reeMarkedGmEquationEmbedding_inverse_comparison {n : ℕ} (hn : 1 ≤ n) :
    (reeMarkedGmEquationEmbedding hn).comp
      (reeMarkedGmInvariantFieldEquiv hn).symm.toRingHom =
        (reeInvariantField n).toSubfield.subtype := by
  apply RingHom.ext
  intro x
  change reeFullMarkedGenericEmbedding n
    (reeMarkedGmToFullFunctionField hn
      ((reeMarkedGmToFullFunctionField hn).symm ((reeQuotientBaseFieldEquiv n).symm x))) = _
  rw [RingEquiv.apply_symm_apply]
  exact reeFullMarkedGenericEmbedding_inverse_comparison n x

@[reducible] def reeMarkedGmEquationAlgebra {n : ℕ} (hn : 1 ≤ n) :
    Algebra (actualGm n).functionField (embeddedField n) :=
  (reeMarkedGmEquationEmbedding hn).toAlgebra

def reeFreeSourceEquationFunctionFieldEquiv (n : ℕ) :
    (reeFreeSourceOpen n).toScheme.functionField ≃+* embeddedField n :=
  (functionFieldEquivOfOpenImmersion (reeFreeSourceOpen n).ι).symm.trans
    (equationFunctionFieldEquiv n)

theorem reeActualMarkedGmCover_genericPoint {n : ℕ} (hn : 1 ≤ n) :
    reeActualMarkedGmCover hn (genericPoint (reeFreeSourceOpen n).toScheme) =
      genericPoint (actualGm n) := by
  letI : Surjective (reeActualMarkedGmCover hn) := inferInstanceAs
    (Surjective (reeFreeCover n ≫ (reeGmMarkedNormalization hn).openIso.hom))
  exact genericPoint_eq_of_surjective (reeActualMarkedGmCover hn)
    (reeActualMarkedGmCover hn).surjective

theorem reeMarkedGmEquationEmbedding_actual_cover {n : ℕ} (hn : 1 ≤ n) :
    (reeFreeSourceEquationFunctionFieldEquiv n).toRingHom.comp
      (functionFieldMap (reeActualMarkedGmCover hn)
        (reeActualMarkedGmCover_genericPoint hn)) = reeMarkedGmEquationEmbedding hn := by
  let a := functionFieldEquivOfOpenImmersion (reeFreeSourceOpen n).ι
  let b := functionFieldEquivOfOpenImmersion (reeFreeBaseOpen n).ι
  let c := functionFieldEquivOfOpenImmersion (reeGmMarkedNormalization hn).openIso.hom
  have hf := genericPoint_eq_of_surjective (reeFreeCover n) (reeFreeCover n).surjective
  have hq : a.toRingHom.comp (reeQuotientFunctionFieldMap n) =
      (functionFieldMap (reeFreeCover n) hf).comp b.toRingHom := by
    change (functionFieldMap (reeFreeSourceOpen n).ι
        (genericPoint_eq_of_isOpenImmersion _)).comp (reeQuotientFunctionFieldMap n) =
      (functionFieldMap (reeFreeCover n) hf).comp
        (functionFieldMap (reeFreeBaseOpen n).ι (genericPoint_eq_of_isOpenImmersion _))
    change (functionFieldMap (reeFreeSourceOpen n).ι
        (genericPoint_eq_of_isOpenImmersion _)).comp
          (functionFieldMap (reeQuotientCurve n) (reeQuotientCurve_genericPoint n)) = _
    exact functionFieldMap_square (reeFreeSourceOpen n).ι (reeQuotientCurve n)
      (reeFreeCover n) (reeFreeBaseOpen n).ι
      (genericPoint_eq_of_isOpenImmersion _) (reeQuotientCurve_genericPoint n) hf
      (genericPoint_eq_of_isOpenImmersion _)
      (morphismRestrict_ι (reeQuotientCurve n) (reeFreeBaseOpen n)).symm
  have hactual : functionFieldMap (reeActualMarkedGmCover hn)
      (reeActualMarkedGmCover_genericPoint hn) =
        (functionFieldMap (reeFreeCover n) hf).comp c.toRingHom := by
    exact functionFieldMap_comp (reeFreeCover n)
      (reeGmMarkedNormalization hn).openIso.hom hf
      (genericPoint_eq_of_isOpenImmersion _)
  apply RingHom.ext
  intro x
  rw [RingHom.comp_apply, hactual, RingHom.comp_apply]
  have h := RingHom.congr_fun hq (b.symm (c x))
  change a (reeQuotientFunctionFieldMap n (b.symm (c x))) =
    functionFieldMap (reeFreeCover n) hf (b (b.symm (c x))) at h
  rw [RingEquiv.apply_symm_apply] at h
  have he := congrArg (fun z => equationFunctionFieldEquiv n (a.symm z)) h
  rw [RingEquiv.symm_apply_apply] at he
  exact he.symm

theorem reeMarkedGmEquation_galois {n : ℕ} (hn : 1 ≤ n) :
    letI := reeMarkedGmEquationAlgebra hn
    IsGalois (actualGm n).functionField (embeddedField n) := by
  letI := reeMarkedGmEquationAlgebra hn
  exact IsGalois.of_equiv_equiv (f := (reeMarkedGmInvariantFieldEquiv hn).symm)
    (g := RingEquiv.refl (embeddedField n))
    (reeMarkedGmEquationEmbedding_inverse_comparison hn)

theorem reeMarkedGmEquation_finite {n : ℕ} (hn : 1 ≤ n) :
    letI := reeMarkedGmEquationAlgebra hn
    FiniteDimensional (actualGm n).functionField (embeddedField n) := by
  letI := reeMarkedGmEquationAlgebra hn
  exact Module.Finite.of_equiv_equiv (reeMarkedGmInvariantFieldEquiv hn).symm
    (RingEquiv.refl (embeddedField n))
    (reeMarkedGmEquationEmbedding_inverse_comparison hn)

end Ree.RationalEquationField
