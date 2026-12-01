/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleJacobsonClosedModuleUnit
public import Ladic.IndEtaleJacobsonModuleGeneralUnit

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Canonical geometric inverse-image units evaluated on any split ind-etale
object with Jacobson closed fiber are invertible. -/
theorem proetaleJacobsonClosedModule_general_unit_app_isIso
    (R : Type u) [CommRing R] (I : Ideal R) (A : IndEtaleAlgebra R)
    (hA : HasSplitWeaklyEtaleCovers A.obj)
    (hI : I.map (algebraMap R A.obj) ≤ Ideal.jacobson ⊥)
    (K : Type (u + 1)) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [T1Space K]
    (M : SheafOfModules.{u + 1} (coefficientRing (Spec (.of R)) K)) :
    IsIso ((((coefficientModulePullbackAdjunction K
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))))).unit.app M).val.app
        (op ((indEtaleAlgebraSpec R).obj (.op A)))) := by
  let ER := (indEtaleCoefficientModuleEquivalence R K).symm
  let ES := (indEtaleCoefficientModuleEquivalence (R ⧸ I) K).symm
  let adj := indEtaleHenselizationModuleAdjunction R I K
  let V := SheafOfModules.evaluation (indEtaleCoefficientRing R K)
    (op (.op A))
  let Q := ER.inverse ⋙ V
  haveI : IsIso (V.map (adj.unit.app (ER.inverse.obj M))) :=
    indEtaleJacobsonModule_general_unit_app_isIso R I A hA hI K M
  haveI : IsIso (Q.map ((indEtaleGeometricModuleAdjunction R I K).unit.app M)) :=
    evaluated_unit_equivalence_transport ER ES adj _
      (indEtaleCoefficientPushforwardComparison R I K) V M
  let adjG := coefficientModulePullbackAdjunction K
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
  have h := congrArg (fun f => Q.map f)
    (Adjunction.unit_leftAdjointUniq_hom_app
      (indEtaleGeometricModuleAdjunction R I K) adjG M)
  change IsIso (Q.map (adjG.unit.app M))
  rw [← h, Functor.map_comp]
  infer_instance

/-- The same canonical statement in the universe-lifted coefficient API
used by geometric Fourier transforms, nearby cycles and localization. -/
theorem largeCoefficientJacobsonClosed_general_unit_app_isIso
    (R : Type u) [CommRing R] (I : Ideal R) (A : IndEtaleAlgebra R)
    (hA : HasSplitWeaklyEtaleCovers A.obj)
    (hI : I.map (algebraMap R A.obj) ≤ Ideal.jacobson ⊥)
    (K : Type u) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [T1Space K]
    (M : SheafOfModules.{u + 1} (largeCoefficientRing (Spec (.of R)) K)) :
    IsIso ((((largeCoefficientPullbackAdjunction K
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))))).unit.app M).val.app
        (op ((indEtaleAlgebraSpec R).obj (.op A)))) :=
  proetaleJacobsonClosedModule_general_unit_app_isIso R I A hA hI (ULift.{u + 1} K) M

end Ladic
