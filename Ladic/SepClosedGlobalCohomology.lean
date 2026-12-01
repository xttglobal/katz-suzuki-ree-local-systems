/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientGlobalSections
public import Ladic.SepClosedCoefficientEvaluation
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

@[expose] public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Defined global sections of coefficient modules are exact over a
separably closed field. Restricting scalars to constant coefficients is
exact, and terminal evaluation is exact by splitting weakly étale covers. -/
theorem sepClosedCoefficientGlobalSections_preservesHomology
    (K : Type u) [Field K] [IsSepClosed K]
    (L : Type u) [CommRing L] [TopologicalSpace L] [IsTopologicalRing L] :
    (largeCoefficientGlobalSections L (Spec (.of K))).PreservesHomology := by
  let E := SheafOfModules.evaluation.{u + 1} (largeCoefficientRing (Spec (.of K)) L)
    (op (ProEt.mk (𝟙 (Spec (.of K)))))
  letI : E.PreservesHomology := sepClosedCoefficientTerminalEvaluation_preservesHomology K L
  letI : PreservesFiniteLimits E := Functor.preservesFiniteLimits_of_preservesHomology E
  letI : PreservesFiniteColimits E := Functor.preservesFiniteColimits_of_preservesHomology E
  -- RingCat remembers only Ring, whereas restriction-of-scalars exactness
  -- is stated for CommRing. Recover the continuous-function ring.
  letI : CommRing ((largeCoefficientRing (Spec (.of K)) L).obj.obj
      (op (ProEt.mk (𝟙 (Spec (.of K)))))) :=
    inferInstanceAs (CommRing C(Spec (.of K), ULift.{u + 1} L))
  let S := ModuleCat.restrictScalars.{u + 1}
    (largeCoefficientConstantMap L (ProEt.mk (𝟙 (Spec (.of K)))))
  haveI : PreservesFiniteLimits S := inferInstance
  haveI : PreservesFiniteColimits S := inferInstance
  change (E ⋙ S).PreservesHomology
  exact Functor.preservesHomologyOfExact (E ⋙ S)

/-- Positive independently derived module global sections vanish over a
separably closed field, for every continuous coefficient module. -/
theorem sepClosedCoefficientGlobalCohomology_isZero
    (K : Type u) [Field K] [IsSepClosed K]
    (L : Type u) [CommRing L] [TopologicalSpace L] [IsTopologicalRing L]
    (M : SheafOfModules.{u + 1} (largeCoefficientRing (Spec (.of K)) L)) (n : ℕ) :
    IsZero ((largeCoefficientGlobalCohomology L (Spec (.of K)) (n + 1)).obj M) := by
  let F := largeCoefficientGlobalSections L (Spec (.of K))
  letI : F.PreservesHomology := sepClosedCoefficientGlobalSections_preservesHomology K L
  let I := injectiveResolution M
  have hz := (I.cocomplex_exactAt_succ n).isZero_homology
  exact (F.map_isZero hz).of_iso
    (I.isoRightDerivedObj F (n + 1) ≪≫ (exactFunctorHomologyIso F (n + 1)).app I.cocomplex)

/-- Over a separably closed base, global evaluation of higher direct image
agrees with the right-derived module global sections. No properness or
exactness hypothesis on the structure map is required. -/
def higherDirectImageGlobalSectionsIso
    (K : Type u) [Field K] [IsSepClosed K]
    (L : Type u) [CommRing L] [TopologicalSpace L] [IsTopologicalRing L]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) (n : ℕ) :
    largeCoefficientHigherDirectImage L f n ⋙
        largeCoefficientGlobalSections L (Spec (.of K)) ≅
      largeCoefficientGlobalCohomology L X n := by
  letI := sepClosedCoefficientGlobalSections_preservesHomology K L
  exact (rightDerivedExactPostcompIso (largeCoefficientPushforward L f)
      (largeCoefficientGlobalSections L (Spec (.of K))) n).symm ≪≫
    rightDerivedNatIso _ (largeCoefficientPushforwardGlobalSectionsIso L f) n

end Ladic
