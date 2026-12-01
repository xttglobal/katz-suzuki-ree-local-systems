/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.GrossGenericDegree
public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono

@[expose] public noncomputable section

/-! Identify the scheme-theoretic generic fiber of the full Ree quotient with
the spectrum of the equation curve's function field, with its
full-quotient generic-stalk map. Consequently the finite-flat scheme
degree, over every base point, is `reeOrder n`.

The generic-fiber comparison is proved. The natural lift from the source
generic point is finite, flat, a monomorphism and surjective. Flatness
uses cancellation for weakly étale generic-point maps, and surjectivity
uses the previously proved generic-fiber point calculation. Mathlib's
flat-surjective-quasicompact-monomorphism theorem then supplies an
isomorphism. Finite-flat rank commutes with this base change, and its
constancy gives the global answer.

The finite-flat/free-open to étale argument still requires a proof that
the free geometric orbits saturate the degree, that the geometric fibers
are reduced, and then the appropriate étale criterion. This is standard
scheme theory, with no claim of original mathematics.
-/

namespace Ree.RationalEquationField

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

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

/-- Base change of the full quotient to the generic point of its base
curve. -/
def reeQuotientGenericFiber (n : ℕ) : Scheme :=
  pullback (reeQuotientCurve n)
    ((gluedBaseScheme n).fromSpecStalk (genericPoint (gluedBaseScheme n)))

def reeQuotientGenericFiberToCurve (n : ℕ) :
    reeQuotientGenericFiber n ⟶ gluedScheme n :=
  pullback.fst _ _

def reeQuotientGenericFiberCover (n : ℕ) :
    reeQuotientGenericFiber n ⟶ Spec ((gluedBaseScheme n).functionField) :=
  pullback.snd _ _

/-- The generic-stalk naturality square induces this specific map into
the scheme-theoretic generic fiber. -/
def reeQuotientGenericFiberComparison (n : ℕ) :
    Spec ((gluedScheme n).functionField) ⟶ reeQuotientGenericFiber n :=
  pullback.lift ((gluedScheme n).fromSpecStalk (genericPoint (gluedScheme n)))
    (reeQuotientGenericStalkCover n)
    (Ladic.functionFieldMap_fromSpecStalk (reeQuotientCurve n)
      (reeQuotientCurve_genericPoint n)).symm

@[reassoc]
theorem reeQuotientGenericFiberComparison_fst (n : ℕ) :
    reeQuotientGenericFiberComparison n ≫ reeQuotientGenericFiberToCurve n =
      (gluedScheme n).fromSpecStalk (genericPoint (gluedScheme n)) :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem reeQuotientGenericFiberComparison_snd (n : ℕ) :
    reeQuotientGenericFiberComparison n ≫ reeQuotientGenericFiberCover n =
      reeQuotientGenericStalkCover n :=
  pullback.lift_snd _ _ _

instance reeQuotientGenericFiberCover_finite (n : ℕ) :
    IsFinite (reeQuotientGenericFiberCover n) :=
  inferInstanceAs (IsFinite (pullback.snd (reeQuotientCurve n)
    ((gluedBaseScheme n).fromSpecStalk (genericPoint (gluedBaseScheme n)))))

instance reeQuotientGenericFiberCover_flat (n : ℕ) :
    Flat (reeQuotientGenericFiberCover n) :=
  inferInstanceAs (Flat (pullback.snd (reeQuotientCurve n)
    ((gluedBaseScheme n).fromSpecStalk (genericPoint (gluedBaseScheme n)))))

instance reeQuotientGenericFiberComparison_mono (n : ℕ) :
    Mono (reeQuotientGenericFiberComparison n) :=
  mono_of_mono_fac (reeQuotientGenericFiberComparison_fst n)

instance reeQuotientGenericFiberComparison_finite (n : ℕ) :
    IsFinite (reeQuotientGenericFiberComparison n) := by
  haveI : IsFinite (reeQuotientGenericFiberComparison n ≫
      reeQuotientGenericFiberCover n) := by
    rw [reeQuotientGenericFiberComparison_snd]
    infer_instance
  exact IsFinite.of_comp (reeQuotientGenericFiberComparison n)
    (reeQuotientGenericFiberCover n)

instance reeQuotientGenericFiberComparison_flat (n : ℕ) :
    Flat (reeQuotientGenericFiberComparison n) := by
  haveI := genericPointMap_weaklyEtale (gluedBaseScheme n)
  haveI : WeaklyEtale (reeQuotientGenericFiberToCurve n) :=
    inferInstanceAs (WeaklyEtale (pullback.fst (reeQuotientCurve n)
      ((gluedBaseScheme n).fromSpecStalk (genericPoint (gluedBaseScheme n)))))
  haveI : WeaklyEtale (reeQuotientGenericFiberComparison n ≫
      reeQuotientGenericFiberToCurve n) := by
    rw [reeQuotientGenericFiberComparison_fst]
    exact genericPointMap_weaklyEtale (gluedScheme n)
  haveI := WeaklyEtale.of_comp (reeQuotientGenericFiberComparison n)
    (reeQuotientGenericFiberToCurve n)
  infer_instance

instance reeQuotientGenericFiberComparison_surjective (n : ℕ) :
    Surjective (reeQuotientGenericFiberComparison n) := by
  haveI : IsPreimmersion (reeQuotientGenericFiberToCurve n) :=
    inferInstanceAs (IsPreimmersion (pullback.fst (reeQuotientCurve n)
      ((gluedBaseScheme n).fromSpecStalk (genericPoint (gluedBaseScheme n)))))
  constructor
  intro p
  have hp : reeQuotientCurve n (reeQuotientGenericFiberToCurve n p) =
      genericPoint (gluedBaseScheme n) := by
    have hc := congrArg (fun f : reeQuotientGenericFiber n ⟶ gluedBaseScheme n => f p)
      (pullback.condition (f := reeQuotientCurve n)
        (g := (gluedBaseScheme n).fromSpecStalk (genericPoint (gluedBaseScheme n))))
    change reeQuotientCurve n (reeQuotientGenericFiberToCurve n p) =
      (gluedBaseScheme n).fromSpecStalk (genericPoint (gluedBaseScheme n))
        (reeQuotientGenericFiberCover n p) at hc
    exact hc.trans (genericPointMap_apply (gluedBaseScheme n)
      (reeQuotientGenericFiberCover n p))
  refine ⟨IsLocalRing.closedPoint (gluedScheme n).functionField, ?_⟩
  apply (reeQuotientGenericFiberToCurve n).isEmbedding.injective
  rw [← Scheme.Hom.comp_apply, reeQuotientGenericFiberComparison_fst,
    genericPointMap_apply]
  exact (reeQuotientCurve_eq_generic_of_map_eq_generic n
    (reeQuotientGenericFiberToCurve n p) hp).symm

/-- The generic-stalk spectrum is the scheme-theoretic generic fiber,
including its scheme structure. -/
instance reeQuotientGenericFiberComparison_isIso (n : ℕ) :
    IsIso (reeQuotientGenericFiberComparison n) :=
  Flat.isIso_of_surjective_of_mono (reeQuotientGenericFiberComparison n)

theorem reeQuotientGenericFiber_degree (n : ℕ)
    (y : Spec ((gluedBaseScheme n).functionField)) :
    (reeQuotientGenericFiberCover n).finrank y = reeOrder n := by
  rw [← Scheme.Hom.finrank_comp_left_of_isIso
    (reeQuotientGenericFiberComparison n) (reeQuotientGenericFiberCover n),
    reeQuotientGenericFiberComparison_snd]
  exact reeQuotientGenericStalkCover_degree n y

/-- Exact degree of the full quotient morphism at every point of the
rational quotient curve, including the branch points. -/
theorem reeQuotientCurve_degree (n : ℕ) (y : gluedBaseScheme n) :
    (reeQuotientCurve n).finrank y = reeOrder n := by
  let z := IsLocalRing.closedPoint (gluedBaseScheme n).functionField
  calc
    (reeQuotientCurve n).finrank y =
        (reeQuotientCurve n).finrank (genericPoint (gluedBaseScheme n)) :=
      reeQuotientCurve_finrank_constant n y _
    _ = (reeQuotientGenericFiberCover n).finrank z := by
      change _ = (pullback.snd (reeQuotientCurve n)
        ((gluedBaseScheme n).fromSpecStalk (genericPoint (gluedBaseScheme n)))).finrank z
      rw [Scheme.Hom.finrank_pullback_snd, genericPointMap_apply]
    _ = reeOrder n := reeQuotientGenericFiber_degree n z

end Ree.RationalEquationField
