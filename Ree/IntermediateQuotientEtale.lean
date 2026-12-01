/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateQuotientDegree

/-! The intermediate rational cover is generically étale. Separability
is inherited from the constructed full invariant-field Galois extension,
and transported through the generic-stalk map. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry

instance reeIntermediateField_separable (n : ℕ) :
    Algebra.IsSeparable (reeInvariantInBase n) (Base n) := by
  letI : Algebra (reeInvariantInBase n) (embeddedField n) :=
    ((algebraMap (Base n) (embeddedField n)).comp
      (algebraMap (reeInvariantInBase n) (Base n))).toAlgebra
  have he : (algebraMap (reeInvariantInBase n) (embeddedField n)).comp
      (reeInvariantInBaseEquiv n).symm.toRingEquiv.toRingHom =
      (RingEquiv.refl (embeddedField n)).toRingHom.comp
        (algebraMap (reeInvariantField n) (embeddedField n)) := by
    apply RingHom.ext
    intro x
    exact congrArg Subtype.val ((reeInvariantInBaseEquiv n).apply_symm_apply x)
  letI : Algebra.IsSeparable (reeInvariantInBase n) (embeddedField n) :=
    Algebra.IsSeparable.of_equiv_equiv (reeInvariantInBaseEquiv n).symm.toRingEquiv
      (RingEquiv.refl (embeddedField n)) he
  let j : Base n →ₐ[reeInvariantInBase n] embeddedField n :=
    { algebraMap (Base n) (embeddedField n) with commutes' := fun _ => rfl }
  exact Algebra.IsSeparable.of_algHom (reeInvariantInBase n) (embeddedField n) j

theorem reeIntermediateFunctionField_separable (n : ℕ) :
    letI := reeIntermediateFunctionFieldAlgebra n
    Algebra.IsSeparable (gluedBaseScheme n).functionField (gluedBaseScheme n).functionField := by
  letI := reeIntermediateFunctionFieldAlgebra n
  have he : (reeIntermediateFunctionFieldMap n).comp
      (reeIntermediateBaseFieldEquiv n).symm.toRingHom =
      (baseFunctionFieldEquiv n).symm.toRingHom.comp
        (algebraMap (reeInvariantInBase n) (Base n)) := by
    apply RingHom.ext
    intro x
    apply (baseFunctionFieldEquiv n).injective
    have h := RingHom.congr_fun (reeIntermediateFunctionFieldMap_comparison n)
      ((reeIntermediateBaseFieldEquiv n).symm x)
    change baseFunctionFieldEquiv n
        (reeIntermediateFunctionFieldMap n ((reeIntermediateBaseFieldEquiv n).symm x)) =
      baseFunctionFieldEquiv n
        ((baseFunctionFieldEquiv n).symm (algebraMap (reeInvariantInBase n) (Base n) x))
    rw [RingEquiv.apply_symm_apply]
    refine h.trans ?_
    change algebraMap (reeInvariantInBase n) (Base n)
      (reeIntermediateBaseFieldEquiv n ((reeIntermediateBaseFieldEquiv n).symm x)) = _
    rw [RingEquiv.apply_symm_apply]
  exact Algebra.IsSeparable.of_equiv_equiv (reeIntermediateBaseFieldEquiv n).symm
    (baseFunctionFieldEquiv n).symm he

instance reeIntermediateGenericStalkCover_etale (n : ℕ) :
    Etale (reeIntermediateGenericStalkCover n) := by
  letI := reeIntermediateFunctionFieldAlgebra n
  letI : Module (gluedBaseScheme n).functionField (gluedBaseScheme n).functionField := Algebra.toModule
  letI := reeIntermediateFunctionField_finite n
  letI := reeIntermediateFunctionField_separable n
  letI : Algebra.FormallyEtale (gluedBaseScheme n).functionField
      (gluedBaseScheme n).functionField := Algebra.FormallyEtale.of_isSeparable _ _
  haveI : Algebra.Etale (gluedBaseScheme n).functionField
      (gluedBaseScheme n).functionField :=
    ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  rw [reeIntermediateGenericStalkCover, HasRingHomProperty.Spec_iff (P := @Etale)]
  change Algebra.Etale (gluedBaseScheme n).functionField (gluedBaseScheme n).functionField
  infer_instance

instance reeIntermediateGenericFiberCover_etale (n : ℕ) :
    Etale (reeIntermediateGenericFiberCover n) := by
  have he : reeIntermediateGenericFiberCover n =
      inv (reeIntermediateGenericFiberComparison n) ≫ reeIntermediateGenericStalkCover n := by
    rw [← reeIntermediateGenericFiberComparison_snd, IsIso.inv_hom_id_assoc]
  rw [he]
  infer_instance

end Ree.RationalEquationField
