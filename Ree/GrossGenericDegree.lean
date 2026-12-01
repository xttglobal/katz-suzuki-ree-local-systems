/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.GrossQuotientFlat
public import Ladic.SchemeGenericAutomorphism
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.RingTheory.Etale.Field

@[expose] public noncomputable section

/-! Identify the generic-stalk map of the full Ree quotient with the full
invariant-field inclusion. The algebra between these same two
function-field types belongs to the Borel quotient, so it must not be
used for the full quotient's degree. Here the full-quotient algebra is an
explicit definition, only locally, and appears explicitly in the exported
finite-dimensionality, Galois and degree statements.

This gives degree `reeOrder n` for the generic-stalk field extension and
its finite étale spectrum map. `GrossGenericFiber` supplies the further
comparison with the scheme-theoretic generic fiber and the global
finite-flat degree.

All mathematics used here is standard functoriality of generic stalks and
transport of the full fixed-field Galois theorem.
-/

namespace Ree.RationalEquationField

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

set_option backward.isDefEq.respectTransparency false in
private theorem affineChart_genericMap {R : CommRingCat.{u}} {K : Type u}
    [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} [IsIntegral X] (i : Spec R ⟶ X) [IsOpenImmersion i] :
    Spec.map (CommRingCat.ofHom
        (Ladic.functionFieldEquivOfAffineChart (K := K) i).toRingHom) ≫
      X.fromSpecStalk (genericPoint X) =
        Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ i := by
  let e := IsFractionRing.ringEquivOfRingEquiv
    (K := (Spec R).functionField) (L := K) (RingEquiv.refl R)
  have he : (CommRingCat.ofHom (algebraMap R (Spec R).functionField)) ≫
      CommRingCat.ofHom e.toRingHom = CommRingCat.ofHom (algebraMap R K) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    exact IsFractionRing.ringEquivOfRingEquiv_algebraMap (RingEquiv.refl R) r
  have hi := Ladic.functionFieldMap_fromSpecStalk i
    (genericPoint_eq_of_isOpenImmersion i)
  rw [Ladic.functionFieldMap_open] at hi
  calc
    _ = (Spec.map (CommRingCat.ofHom e.toRingHom) ≫
          Spec.map (CommRingCat.ofHom
            (Ladic.functionFieldEquivOfOpenImmersion i).toRingHom)) ≫
        X.fromSpecStalk (genericPoint X) := by
      rw [← Spec.map_comp]
      rfl
    _ = Spec.map (CommRingCat.ofHom e.toRingHom) ≫
        ((Spec R).fromSpecStalk (genericPoint (Spec R)) ≫ i) := by
      rw [Category.assoc, hi]
    _ = Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ i := by
      rw [Spec.fromSpecStalk_eq', ← Category.assoc, ← Spec.map_comp]
      change Spec.map
        (CommRingCat.ofHom (algebraMap R (Spec R).functionField) ≫
          CommRingCat.ofHom e.toRingHom) ≫ i = _
      rw [he]

private theorem identifiedGeneric_map {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    {L K : Type u} [Field L] [Field K]
    (dX : X.functionField ≃+* L) (dY : Y.functionField ≃+* K)
    (f : X ⟶ Y) (hf : f (genericPoint X) = genericPoint Y) (e : K →+* L)
    (he : (Spec.map (CommRingCat.ofHom dX.toRingHom) ≫
        X.fromSpecStalk (genericPoint X)) ≫ f =
      Spec.map (CommRingCat.ofHom e) ≫
        (Spec.map (CommRingCat.ofHom dY.toRingHom) ≫
          Y.fromSpecStalk (genericPoint Y))) :
    dX.toRingHom.comp (Ladic.functionFieldMap f hf) = e.comp dY.toRingHom := by
  have hs : Spec.map (CommRingCat.ofHom dX.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (Ladic.functionFieldMap f hf)) =
      Spec.map (CommRingCat.ofHom e) ≫ Spec.map (CommRingCat.ofHom dY.toRingHom) := by
    apply (cancel_mono (Y.fromSpecStalk (genericPoint Y))).mp
    rw [Category.assoc, Ladic.functionFieldMap_fromSpecStalk,
      ← Category.assoc, he, Category.assoc]
  rw [← Spec.map_comp, ← Spec.map_comp] at hs
  exact congrArg CommRingCat.Hom.hom
    (congrArg Quiver.Hom.unop (Scheme.Spec.map_injective hs))

theorem reeQuotientCurve_genericPoint (n : ℕ) :
    reeQuotientCurve n (genericPoint (gluedScheme n)) =
      genericPoint (gluedBaseScheme n) :=
  Ladic.genericPoint_eq_of_surjective (reeQuotientCurve n)
    (reeQuotientCurve n).surjective

/-- Pullback on the generic stalks of the full Ree quotient. -/
def reeQuotientFunctionFieldMap (n : ℕ) :
    (gluedBaseScheme n).functionField →+* (gluedScheme n).functionField :=
  Ladic.functionFieldMap (reeQuotientCurve n) (reeQuotientCurve_genericPoint n)

theorem reeQuotientFunctionFieldMap_comparison (n : ℕ) :
    (equationFunctionFieldEquiv n).toRingHom.comp (reeQuotientFunctionFieldMap n) =
      (reeQuotientFieldEmbedding n).toRingHom.comp
        (baseFunctionFieldEquiv n).toRingHom := by
  letI : IsOpenImmersion (X := Spec (.of (PolynomialBase n))) (affineBaseToGlued n) :=
    affineBaseToGlued_open n
  apply identifiedGeneric_map (equationFunctionFieldEquiv n) (baseFunctionFieldEquiv n)
    (reeQuotientCurve n) (reeQuotientCurve_genericPoint n)
    (reeQuotientFieldEmbedding n).toRingHom
  change equationGenericPoint n ≫ reeQuotientCurve n = _
  rw [reeQuotientCurve_generic]
  rw [show Spec.map (CommRingCat.ofHom (baseFunctionFieldEquiv n).toRingHom) ≫
      (gluedBaseScheme n).fromSpecStalk (genericPoint (gluedBaseScheme n)) =
        Spec.map (CommRingCat.ofHom (algebraMap (PolynomialBase n) (Base n))) ≫
          affineBaseToGlued n from affineChart_genericMap (affineBaseToGlued n)]
  rw [← Category.assoc, ← Spec.map_comp]
  rfl

/-- Identify the geometric base field with the full invariant field. -/
def reeQuotientBaseFieldEquiv (n : ℕ) :
    (gluedBaseScheme n).functionField ≃+* reeInvariantField n :=
  (baseFunctionFieldEquiv n).trans (reeInvariantRationalEquiv n).toRingEquiv

/-- Deliberately not a global instance: the Borel quotient has an
algebra structure on these same types. -/
@[reducible] def reeQuotientFunctionFieldAlgebra (n : ℕ) :
    Algebra (gluedBaseScheme n).functionField (gluedScheme n).functionField :=
  (reeQuotientFunctionFieldMap n).toAlgebra

attribute [local instance] reeQuotientFunctionFieldAlgebra

theorem reeQuotientFunctionField_inverse_comparison (n : ℕ) :
    (reeQuotientFunctionFieldMap n).comp (reeQuotientBaseFieldEquiv n).symm.toRingHom =
      (equationFunctionFieldEquiv n).symm.toRingHom.comp
        (algebraMap (reeInvariantField n) (embeddedField n)) := by
  apply RingHom.ext
  intro x
  apply (equationFunctionFieldEquiv n).injective
  have h := RingHom.congr_fun (reeQuotientFunctionFieldMap_comparison n)
    ((reeQuotientBaseFieldEquiv n).symm x)
  change equationFunctionFieldEquiv n
      (reeQuotientFunctionFieldMap n ((reeQuotientBaseFieldEquiv n).symm x)) =
    equationFunctionFieldEquiv n
      ((equationFunctionFieldEquiv n).symm
        (algebraMap (reeInvariantField n) (embeddedField n) x))
  rw [RingEquiv.apply_symm_apply]
  refine h.trans ?_
  change algebraMap (reeInvariantField n) (embeddedField n)
      (reeQuotientBaseFieldEquiv n ((reeQuotientBaseFieldEquiv n).symm x)) = _
  rw [RingEquiv.apply_symm_apply]

theorem reeQuotientFunctionField_finite (n : ℕ) :
    letI := reeQuotientFunctionFieldAlgebra n
    FiniteDimensional (gluedBaseScheme n).functionField (gluedScheme n).functionField :=
  Module.Finite.of_equiv_equiv (reeQuotientBaseFieldEquiv n).symm
    (equationFunctionFieldEquiv n).symm (reeQuotientFunctionField_inverse_comparison n)

theorem reeQuotientFunctionField_galois (n : ℕ) :
    letI := reeQuotientFunctionFieldAlgebra n
    IsGalois (gluedBaseScheme n).functionField (gluedScheme n).functionField :=
  IsGalois.of_equiv_equiv (f := (reeQuotientBaseFieldEquiv n).symm)
    (g := (equationFunctionFieldEquiv n).symm)
    (reeQuotientFunctionField_inverse_comparison n)

/-- The full quotient's generic-stalk extension has full Ree degree, with
the full quotient's algebra explicitly specified. -/
theorem reeQuotientFunctionField_degree (n : ℕ) :
    letI := reeQuotientFunctionFieldAlgebra n
    Module.finrank (gluedBaseScheme n).functionField (gluedScheme n).functionField =
      reeOrder n := by
  refine (Algebra.finrank_eq_of_equiv_equiv (reeQuotientBaseFieldEquiv n)
    (equationFunctionFieldEquiv n) ?_).trans (reeInvariantField_degree n)
  exact (reeQuotientFunctionFieldMap_comparison n).symm

/-- Spectrum map of the full-quotient generic-stalk inclusion. -/
def reeQuotientGenericStalkCover (n : ℕ) :
    Spec ((gluedScheme n).functionField) ⟶ Spec ((gluedBaseScheme n).functionField) :=
  Spec.map (CommRingCat.ofHom (reeQuotientFunctionFieldMap n))

instance reeQuotientGenericStalkCover_finite (n : ℕ) :
    IsFinite (reeQuotientGenericStalkCover n) := by
  letI := reeQuotientFunctionField_finite n
  rw [reeQuotientGenericStalkCover, IsFinite.SpecMap_iff]
  change Module.Finite (gluedBaseScheme n).functionField (gluedScheme n).functionField
  infer_instance

instance reeQuotientGenericStalkCover_etale (n : ℕ) :
    Etale (reeQuotientGenericStalkCover n) := by
  letI := reeQuotientFunctionField_finite n
  letI := reeQuotientFunctionField_galois n
  letI : Algebra.FormallyEtale (gluedBaseScheme n).functionField
      (gluedScheme n).functionField := Algebra.FormallyEtale.of_isSeparable _ _
  haveI : Algebra.Etale (gluedBaseScheme n).functionField
      (gluedScheme n).functionField :=
    ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  rw [reeQuotientGenericStalkCover, HasRingHomProperty.Spec_iff (P := @Etale)]
  change Algebra.Etale (gluedBaseScheme n).functionField (gluedScheme n).functionField
  infer_instance

theorem reeQuotientGenericStalkCover_degree (n : ℕ)
    (y : Spec ((gluedBaseScheme n).functionField)) :
    (reeQuotientGenericStalkCover n).finrank y = reeOrder n := by
  letI := reeQuotientFunctionField_finite n
  change (Spec.map (CommRingCat.ofHom
    (algebraMap (gluedBaseScheme n).functionField (gluedScheme n).functionField))).finrank y = _
  rw [Scheme.Hom.finrank_SpecMap_algebraMap,
    Module.rankAtStalk_eq_finrank_of_free]
  exact reeQuotientFunctionField_degree n

end Ree.RationalEquationField
