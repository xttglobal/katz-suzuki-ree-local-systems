/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.TorsorDirectImageExact
public import Ladic.CoefficientLisseRestriction
public import Ladic.CoefficientHigherDirectImageCore
public import Ladic.Restriction
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

@[expose] public section
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u w
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic.FiniteCover
variable {X : Scheme.{u}} (K : Type u) [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K] (U : X.ProEt)

/-- Direct image from a pro-étale covering object preserves injectives.
Its left adjoint is exact restriction through the slice equivalence. -/
instance coveringPushforward_preservesInjectives :
    (largeCoefficientPushforward K U.hom).PreservesInjectiveObjects := by
  haveI : (coefficientSliceRestriction (ULift.{u + 1} K) U).PreservesMonomorphisms := by
    unfold coefficientSliceRestriction
    infer_instance
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (coefficientSliceRestrictionPushforwardAdjunction (ULift.{u + 1} K) U)

variable {U} {G : Type w} [Group G] [Finite G]
  (a : G →* Aut U) [IsIso (proetaleDeckMap a)]
  (hU : (ProEt.topology X).CoversTop (fun _ : Unit => U))

include a hU

theorem geometricTorsorPushforward_preservesEpimorphisms :
    (largeCoefficientPushforward K U.hom).PreservesEpimorphisms := by
  letI := torsorDirectImage_preservesEpimorphisms a (largeCoefficientRing X K) hU
  exact Functor.preservesEpimorphisms.of_iso (proetaleSliceDirectImageIso U (ULift.{u + 1} K))

/-- Exactness of the geometric direct image along a finite torsor. -/
theorem geometricTorsorPushforward_preservesHomology :
    (largeCoefficientPushforward K U.hom).PreservesHomology := by
  letI := geometricTorsorPushforward_preservesEpimorphisms K a hU
  exact Functor.preservesHomology_of_preservesEpis_and_kernels _

theorem geometricTorsorPushforward_shortExact
    (S : ShortComplex (SheafOfModules.{u + 1} (largeCoefficientRing U.left K)))
    (hS : S.ShortExact) : (S.map (largeCoefficientPushforward K U.hom)).ShortExact := by
  letI := geometricTorsorPushforward_preservesHomology K a hU
  letI := geometricTorsorPushforward_preservesEpimorphisms K a hU
  haveI := hS.mono_f
  haveI := hS.epi_g
  exact hS.map _

end Ladic.FiniteCover
