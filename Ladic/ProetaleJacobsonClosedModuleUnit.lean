/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IndEtaleCoefficientPushforwardComparison
public import Ladic.AdjunctionEquivalenceTransport
public import Ladic.CoefficientModulePullback
public import Ladic.CoefficientPullback

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The constructed affine module inverse image, transported along the
proved dense module equivalences, is left adjoint to geometric
coefficient direct image. -/
noncomputable def indEtaleGeometricModuleAdjunction
    (R : Type u) [CommRing R] (I : Ideal R)
    (K : Type (u + 1)) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [T1Space K] :
    ((indEtaleCoefficientModuleEquivalence R K).functor ⋙
      indEtaleHenselizationModulePullback R I K ⋙
        (indEtaleCoefficientModuleEquivalence (R ⧸ I) K).inverse) ⊣
      coefficientPushforward (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) K :=
  adjunctionEquivalenceTransport (indEtaleCoefficientModuleEquivalence R K).symm
    (indEtaleCoefficientModuleEquivalence (R ⧸ I) K).symm
    (indEtaleHenselizationModuleAdjunction R I K)
    (coefficientPushforward (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) K)
    (indEtaleCoefficientPushforwardComparison R I K)

/-- The canonical geometric coefficient-module inverse-image unit is an
isomorphism on the base affine sections for a Jacobson closed subscheme
of a split ring. All module descent and scalar compatibility are proved;
the coefficient assumption is T1, as satisfied by Hausdorff adic rings. -/
theorem proetaleJacobsonClosedModule_unit_app_isIso
    (R : Type u) [CommRing R] (hR : HasSplitWeaklyEtaleCovers R)
    (I : Ideal R) (hI : I ≤ Ideal.jacobson ⊥)
    (K : Type (u + 1)) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [T1Space K]
    (M : SheafOfModules.{u + 1} (coefficientRing (Spec (.of R)) K)) :
    IsIso ((((coefficientModulePullbackAdjunction K
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))))).unit.app M).val.app
        (op ((indEtaleAlgebraSpec R).obj (.op (indEtaleSelf R))))) := by
  let ER := (indEtaleCoefficientModuleEquivalence R K).symm
  let ES := (indEtaleCoefficientModuleEquivalence (R ⧸ I) K).symm
  let adj := indEtaleHenselizationModuleAdjunction R I K
  let V := SheafOfModules.evaluation (indEtaleCoefficientRing R K)
    (op (.op (indEtaleSelf R)))
  let Q := ER.inverse ⋙ V
  haveI : IsIso (V.map (adj.unit.app (ER.inverse.obj M))) :=
    indEtaleJacobsonModule_unit_app_isIso R hR I hI K M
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
theorem largeCoefficientJacobsonClosed_unit_app_isIso
    (R : Type u) [CommRing R] (hR : HasSplitWeaklyEtaleCovers R)
    (I : Ideal R) (hI : I ≤ Ideal.jacobson ⊥)
    (K : Type u) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [T1Space K]
    (M : SheafOfModules.{u + 1} (largeCoefficientRing (Spec (.of R)) K)) :
    IsIso ((((largeCoefficientPullbackAdjunction K
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))))).unit.app M).val.app
        (op ((indEtaleAlgebraSpec R).obj (.op (indEtaleSelf R))))) :=
  proetaleJacobsonClosedModule_unit_app_isIso R hR I hI (ULift.{u + 1} K) M

end Ladic
