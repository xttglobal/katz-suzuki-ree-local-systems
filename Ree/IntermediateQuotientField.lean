/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateQuotientFiniteFlat
public import Ree.GrossGenericDegree

/-! The generic-stalk map of the rational intermediate cover, including
its degree q³+1. Both schemes use the same rational model, so the
algebra structure is specified explicitly and is never made global. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry TopologicalSpace

theorem reeIntermediateFunctionFieldMap_comparison (n : ℕ) :
    (baseFunctionFieldEquiv n).toRingHom.comp (reeIntermediateFunctionFieldMap n) =
      (reeIntermediateFieldEmbedding n).toRingHom.comp (baseFunctionFieldEquiv n).toRingHom := by
  have hs : Spec.map (CommRingCat.ofHom (baseFunctionFieldEquiv n).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (reeIntermediateFunctionFieldMap n)) =
      Spec.map (CommRingCat.ofHom (reeIntermediateFieldEmbedding n).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (baseFunctionFieldEquiv n).toRingHom) := by
    apply (cancel_mono ((gluedBaseScheme n).fromSpecStalk
      (genericPoint (gluedBaseScheme n)))).mp
    have hmap : Spec.map (CommRingCat.ofHom (reeIntermediateFunctionFieldMap n)) ≫
        (gluedBaseScheme n).fromSpecStalk (genericPoint (gluedBaseScheme n)) =
        (gluedBaseScheme n).fromSpecStalk (genericPoint (gluedBaseScheme n)) ≫
          reeIntermediateCurve n :=
      Ladic.functionFieldMap_fromSpecStalk (reeIntermediateCurve n) (reeIntermediateCurve_genericPoint n)
    rw [Category.assoc, hmap, ← Category.assoc]
    exact reeIntermediateCurve_generic n
  rw [← Spec.map_comp, ← Spec.map_comp] at hs
  exact congrArg CommRingCat.Hom.hom
    (congrArg Quiver.Hom.unop (Scheme.Spec.map_injective hs))

def reeIntermediateBaseFieldEquiv (n : ℕ) :
    (gluedBaseScheme n).functionField ≃+* reeInvariantInBase n :=
  (baseFunctionFieldEquiv n).trans
    (RatFunc.Luroth.algEquiv (reeInvariantInBase_ne_bot n)).toRingEquiv

@[reducible] def reeIntermediateFunctionFieldAlgebra (n : ℕ) :
    Algebra (gluedBaseScheme n).functionField (gluedBaseScheme n).functionField :=
  (reeIntermediateFunctionFieldMap n).toAlgebra

attribute [local instance] reeIntermediateFunctionFieldAlgebra

theorem reeIntermediateFunctionField_degree (n : ℕ) :
    letI := reeIntermediateFunctionFieldAlgebra n
    letI : Module (gluedBaseScheme n).functionField (gluedBaseScheme n).functionField := Algebra.toModule
    Module.finrank (gluedBaseScheme n).functionField (gluedBaseScheme n).functionField =
      q n^3 + 1 := by
  letI := reeIntermediateFunctionFieldAlgebra n
  letI : Module (gluedBaseScheme n).functionField (gluedBaseScheme n).functionField := Algebra.toModule
  refine (Algebra.finrank_eq_of_equiv_equiv (reeIntermediateBaseFieldEquiv n)
    (baseFunctionFieldEquiv n) ?_).trans (reeIntermediateField_degree n)
  apply RingHom.ext
  intro x
  exact (RingHom.congr_fun (reeIntermediateFunctionFieldMap_comparison n) x).symm

theorem reeIntermediateFunctionField_finite (n : ℕ) :
    letI := reeIntermediateFunctionFieldAlgebra n
    letI : Module (gluedBaseScheme n).functionField (gluedBaseScheme n).functionField := Algebra.toModule
    FiniteDimensional (gluedBaseScheme n).functionField (gluedBaseScheme n).functionField := by
  letI := reeIntermediateFunctionFieldAlgebra n
  letI : Module (gluedBaseScheme n).functionField (gluedBaseScheme n).functionField := Algebra.toModule
  exact FiniteDimensional.of_finrank_pos (by rw [reeIntermediateFunctionField_degree]; omega)

def reeIntermediateGenericStalkCover (n : ℕ) :
    Spec ((gluedBaseScheme n).functionField) ⟶ Spec ((gluedBaseScheme n).functionField) :=
  Spec.map (CommRingCat.ofHom (reeIntermediateFunctionFieldMap n))

instance reeIntermediateGenericStalkCover_finite (n : ℕ) :
    IsFinite (reeIntermediateGenericStalkCover n) := by
  letI := reeIntermediateFunctionFieldAlgebra n
  letI : Module (gluedBaseScheme n).functionField (gluedBaseScheme n).functionField := Algebra.toModule
  letI := reeIntermediateFunctionField_finite n
  rw [reeIntermediateGenericStalkCover, IsFinite.SpecMap_iff]
  change Module.Finite (gluedBaseScheme n).functionField (gluedBaseScheme n).functionField
  infer_instance

theorem reeIntermediateGenericStalkCover_degree (n : ℕ)
    (y : Spec ((gluedBaseScheme n).functionField)) :
    (reeIntermediateGenericStalkCover n).finrank y = q n^3 + 1 := by
  letI := reeIntermediateFunctionFieldAlgebra n
  letI : Module (gluedBaseScheme n).functionField (gluedBaseScheme n).functionField := Algebra.toModule
  letI := reeIntermediateFunctionField_finite n
  change (Spec.map (CommRingCat.ofHom
    (algebraMap (gluedBaseScheme n).functionField (gluedBaseScheme n).functionField))).finrank y = _
  rw [Scheme.Hom.finrank_SpecMap_algebraMap, Module.rankAtStalk_eq_finrank_of_free]
  exact reeIntermediateFunctionField_degree n

end Ree.RationalEquationField
