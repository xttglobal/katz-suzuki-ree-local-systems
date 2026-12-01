/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateQuotientField
public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono

@[expose] public noncomputable section

/-! The intermediate rational cover has constant scheme degree q³+1. The
natural map from the source generic-stalk spectrum to the generic fiber is
proved to be an isomorphism. The field degree is thereby transported to the
finite-flat rank at every base point. -/

namespace Ree.RationalEquationField

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

theorem reeIntermediateCurve_eq_generic_of_map_eq_generic (n : ℕ)
    (x : gluedBaseScheme n)
    (hx : reeIntermediateCurve n x = genericPoint (gluedBaseScheme n)) :
    x = genericPoint (gluedBaseScheme n) := by
  obtain ⟨z, rfl⟩ := (gluedCoverMap_surjective n).surj x
  have hz : reeQuotientCurve n z = genericPoint (gluedBaseScheme n) :=
    (congrArg (fun f : gluedScheme n ⟶ gluedBaseScheme n => f z)
      (reeIntermediateCurve_factor n)).symm.trans hx
  rw [reeQuotientCurve_eq_generic_of_map_eq_generic n z hz, gluedCover_genericPoint]

theorem reeIntermediateCurve_finrank_constant (n : ℕ) (y z : gluedBaseScheme n) :
    (reeIntermediateCurve n).finrank y = (reeIntermediateCurve n).finrank z :=
  (reeIntermediateCurve n).isLocallyConstant_finrank.apply_eq_of_preconnectedSpace y z

private theorem genericPointMap_apply (X : Scheme) [IsIntegral X]
    (z : Spec X.functionField) :
    X.fromSpecStalk (genericPoint X) z = genericPoint X := by
  letI : Subsingleton (Spec X.functionField) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum X.functionField))
  rw [Subsingleton.elim z (IsLocalRing.closedPoint X.functionField)]
  exact Scheme.fromSpecStalk_closedPoint

private theorem genericPointMap_flat (X : Scheme) [IsIntegral X] :
    Flat (X.fromSpecStalk (genericPoint X)) := by
  apply Flat.of_stalkMap
  intro z
  have hf : IsField (X.presheaf.stalk (X.fromSpecStalk (genericPoint X) z)) := by
    rw [genericPointMap_apply]
    exact Field.toIsField X.functionField
  exact RingHom.Flat.of_isField hf _

private theorem genericPointMap_weaklyEtale (X : Scheme) [IsIntegral X] :
    WeaklyEtale (X.fromSpecStalk (genericPoint X)) := by
  haveI := genericPointMap_flat X
  exact ⟨inferInstance, inferInstance⟩

/-- Base change of the intermediate quotient to the generic point of its base
curve. -/
def reeIntermediateGenericFiber (n : ℕ) : Scheme :=
  pullback (reeIntermediateCurve n)
    ((gluedBaseScheme n).fromSpecStalk (genericPoint (gluedBaseScheme n)))

def reeIntermediateGenericFiberToCurve (n : ℕ) :
    reeIntermediateGenericFiber n ⟶ gluedBaseScheme n :=
  pullback.fst _ _

def reeIntermediateGenericFiberCover (n : ℕ) :
    reeIntermediateGenericFiber n ⟶ Spec ((gluedBaseScheme n).functionField) :=
  pullback.snd _ _

/-- The generic-stalk naturality square induces this specific map into
the scheme-theoretic generic fiber. -/
def reeIntermediateGenericFiberComparison (n : ℕ) :
    Spec ((gluedBaseScheme n).functionField) ⟶ reeIntermediateGenericFiber n :=
  pullback.lift ((gluedBaseScheme n).fromSpecStalk (genericPoint (gluedBaseScheme n)))
    (reeIntermediateGenericStalkCover n)
    (Ladic.functionFieldMap_fromSpecStalk (reeIntermediateCurve n)
      (reeIntermediateCurve_genericPoint n)).symm

@[reassoc]
theorem reeIntermediateGenericFiberComparison_fst (n : ℕ) :
    reeIntermediateGenericFiberComparison n ≫ reeIntermediateGenericFiberToCurve n =
      (gluedBaseScheme n).fromSpecStalk (genericPoint (gluedBaseScheme n)) :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem reeIntermediateGenericFiberComparison_snd (n : ℕ) :
    reeIntermediateGenericFiberComparison n ≫ reeIntermediateGenericFiberCover n =
      reeIntermediateGenericStalkCover n :=
  pullback.lift_snd _ _ _

instance reeIntermediateGenericFiberCover_finite (n : ℕ) :
    IsFinite (reeIntermediateGenericFiberCover n) :=
  inferInstanceAs (IsFinite (pullback.snd (reeIntermediateCurve n)
    ((gluedBaseScheme n).fromSpecStalk (genericPoint (gluedBaseScheme n)))))

instance reeIntermediateGenericFiberCover_flat (n : ℕ) :
    Flat (reeIntermediateGenericFiberCover n) :=
  inferInstanceAs (Flat (pullback.snd (reeIntermediateCurve n)
    ((gluedBaseScheme n).fromSpecStalk (genericPoint (gluedBaseScheme n)))))

instance reeIntermediateGenericFiberComparison_mono (n : ℕ) :
    Mono (reeIntermediateGenericFiberComparison n) :=
  mono_of_mono_fac (reeIntermediateGenericFiberComparison_fst n)

instance reeIntermediateGenericFiberComparison_finite (n : ℕ) :
    IsFinite (reeIntermediateGenericFiberComparison n) := by
  haveI : IsFinite (reeIntermediateGenericFiberComparison n ≫
      reeIntermediateGenericFiberCover n) := by
    rw [reeIntermediateGenericFiberComparison_snd]
    infer_instance
  exact IsFinite.of_comp (reeIntermediateGenericFiberComparison n)
    (reeIntermediateGenericFiberCover n)

instance reeIntermediateGenericFiberComparison_flat (n : ℕ) :
    Flat (reeIntermediateGenericFiberComparison n) := by
  haveI := genericPointMap_weaklyEtale (gluedBaseScheme n)
  haveI : WeaklyEtale (reeIntermediateGenericFiberToCurve n) :=
    inferInstanceAs (WeaklyEtale (pullback.fst (reeIntermediateCurve n)
      ((gluedBaseScheme n).fromSpecStalk (genericPoint (gluedBaseScheme n)))))
  haveI : WeaklyEtale (reeIntermediateGenericFiberComparison n ≫
      reeIntermediateGenericFiberToCurve n) := by
    rw [reeIntermediateGenericFiberComparison_fst]
    exact genericPointMap_weaklyEtale (gluedBaseScheme n)
  haveI := WeaklyEtale.of_comp (reeIntermediateGenericFiberComparison n)
    (reeIntermediateGenericFiberToCurve n)
  infer_instance

instance reeIntermediateGenericFiberComparison_surjective (n : ℕ) :
    Surjective (reeIntermediateGenericFiberComparison n) := by
  haveI : IsPreimmersion (reeIntermediateGenericFiberToCurve n) :=
    inferInstanceAs (IsPreimmersion (pullback.fst (reeIntermediateCurve n)
      ((gluedBaseScheme n).fromSpecStalk (genericPoint (gluedBaseScheme n)))))
  constructor
  intro p
  have hp : reeIntermediateCurve n (reeIntermediateGenericFiberToCurve n p) =
      genericPoint (gluedBaseScheme n) := by
    have hc := congrArg (fun f : reeIntermediateGenericFiber n ⟶ gluedBaseScheme n => f p)
      (pullback.condition (f := reeIntermediateCurve n)
        (g := (gluedBaseScheme n).fromSpecStalk (genericPoint (gluedBaseScheme n))))
    change reeIntermediateCurve n (reeIntermediateGenericFiberToCurve n p) =
      (gluedBaseScheme n).fromSpecStalk (genericPoint (gluedBaseScheme n))
        (reeIntermediateGenericFiberCover n p) at hc
    exact hc.trans (genericPointMap_apply (gluedBaseScheme n)
      (reeIntermediateGenericFiberCover n p))
  refine ⟨IsLocalRing.closedPoint (gluedBaseScheme n).functionField, ?_⟩
  apply (reeIntermediateGenericFiberToCurve n).isEmbedding.injective
  rw [← Scheme.Hom.comp_apply, reeIntermediateGenericFiberComparison_fst,
    genericPointMap_apply]
  exact (reeIntermediateCurve_eq_generic_of_map_eq_generic n
    (reeIntermediateGenericFiberToCurve n p) hp).symm

/-- The generic-stalk spectrum is the scheme-theoretic generic fiber,
including its scheme structure. -/
instance reeIntermediateGenericFiberComparison_isIso (n : ℕ) :
    IsIso (reeIntermediateGenericFiberComparison n) :=
  Flat.isIso_of_surjective_of_mono (reeIntermediateGenericFiberComparison n)

theorem reeIntermediateGenericFiber_degree (n : ℕ)
    (y : Spec ((gluedBaseScheme n).functionField)) :
    (reeIntermediateGenericFiberCover n).finrank y = q n^3 + 1 := by
  rw [← Scheme.Hom.finrank_comp_left_of_isIso
    (reeIntermediateGenericFiberComparison n) (reeIntermediateGenericFiberCover n),
    reeIntermediateGenericFiberComparison_snd]
  exact reeIntermediateGenericStalkCover_degree n y

/-- Exact degree of the intermediate quotient morphism at every point of the
rational quotient curve, including the branch points. -/
theorem reeIntermediateCurve_degree (n : ℕ) (y : gluedBaseScheme n) :
    (reeIntermediateCurve n).finrank y = q n^3 + 1 := by
  let z := IsLocalRing.closedPoint (gluedBaseScheme n).functionField
  calc
    (reeIntermediateCurve n).finrank y =
        (reeIntermediateCurve n).finrank (genericPoint (gluedBaseScheme n)) :=
      reeIntermediateCurve_finrank_constant n y _
    _ = (reeIntermediateGenericFiberCover n).finrank z := by
      change _ = (pullback.snd (reeIntermediateCurve n)
        ((gluedBaseScheme n).fromSpecStalk (genericPoint (gluedBaseScheme n)))).finrank z
      rw [Scheme.Hom.finrank_pullback_snd, genericPointMap_apply]
    _ = q n^3 + 1 := reeIntermediateGenericFiber_degree n z

end Ree.RationalEquationField
