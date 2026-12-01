/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartSpecializationInput
import Ladic.CoefficientOpenComposition
import Mathlib.CategoryTheory.Abelian.Basic

/-! For nested open immersions, the map enlarging compact supports is the
unique inclusion commuting with their canonical maps to the ambient
coefficient sheaf. Its map on cohomology respects all pair automorphisms. -/
noncomputable section
namespace Katz.FiniteBoundary
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic
open Katz.GaussChartSpecialization
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 600000

variable (E : Type) [Field E] [TopologicalSpace E] [IsTopologicalRing E]
  {W V P : Scheme} (i : W ⟶ V) (j : V ⟶ P) [IsOpenImmersion i] [IsOpenImmersion j]
local notation "Sh" => SheafOfModules.{1} (largeCoefficientRing P E)
local notation "small" => largeCoefficientOpenBoundarySequence E (i ≫ j)
local notation "large" => largeCoefficientOpenBoundarySequence E j
local notation "L" => largeCoefficientOpenExtension E j
local notation "R" => largeCoefficientOpenRestriction E j
local notation "A" => largeCoefficientOpenExtensionAdjunction E j
local notation "H" => largeCoefficientGlobalCohomology E P
local notation "M₀" => SheafOfModules.unit (largeCoefficientRing P E)

private theorem counit_iso (M : Sh) : IsIso ((A).counit.app (small M).X₁) := by
  let N := (largeCoefficientOpenRestriction E (i ≫ j)).obj M
  let iso := (largeCoefficientOpenExtensionCompIso E i j).app N
  exact (A).isIso_counit_app_of_iso iso.symm

def includeSupports (M : Sh) : (small M).X₁ ⟶ (large M).X₁ := by
  letI := counit_iso E i j M
  exact inv ((A).counit.app (small M).X₁) ≫ (L).map ((R).map (small M).f)

@[reassoc] theorem includeSupports_counit (M : Sh) :
    includeSupports E i j M ≫ (large M).f = (small M).f := by
  letI := counit_iso E i j M
  change (inv ((A).counit.app (small M).X₁) ≫ (L).map ((R).map (small M).f)) ≫
      (A).counit.app M = _
  rw [Category.assoc, show (L).map ((R).map (small M).f) ≫ (A).counit.app M =
    (A).counit.app (small M).X₁ ≫ (small M).f from (A).counit.naturality _, IsIso.inv_hom_id_assoc]

instance includeSupports_mono (M : Sh) : Mono (includeSupports E i j M) := by
  letI : Mono ((small M).f) := (largeCoefficientOpenBoundarySequence_shortExact E (i ≫ j) M).mono_f
  exact mono_of_mono_fac (includeSupports_counit E i j M)

def compactInclusion : CompactHOne E (i ≫ j) →ₗ[E] CompactHOne E j :=
  ((H 1).map (includeSupports E i j M₀)).hom

theorem compactInclusion_naturality (a : CompactPairAut (i ≫ j)) (b : CompactPairAut j)
    (h : a.proper = b.proper) :
    (compactInclusion E i j).comp (compactHOneAction E a) =
      (compactHOneAction E b).comp (compactInclusion E i j) := by
  obtain ⟨aw, ap, ha⟩ := a
  obtain ⟨bv, bp, hb⟩ := b
  change ap = bp at h
  subst bp
  let D := largeCoefficientPushforward E ap.hom
  let s := coefficientOpenNativeRestrictedForward E (i ≫ j) aw ap ha M₀
      (largeCoefficientUnitForward E ap.hom)
  let t := coefficientOpenNativeRestrictedForward E j bv ap hb M₀
      (largeCoefficientUnitForward E ap.hom)
  let f := includeSupports E i j M₀
  have hsmall : s ≫ D.map (small M₀).f = (small M₀).f ≫ largeCoefficientUnitForward E ap.hom :=
    coefficientOpenNativeRestrictedForward_counit E (i ≫ j) aw ap ha _ _
  have hlarge : t ≫ D.map (large M₀).f = (large M₀).f ≫ largeCoefficientUnitForward E ap.hom :=
    coefficientOpenNativeRestrictedForward_counit E j bv ap hb _ _
  letI : Mono (large M₀).f := (largeCoefficientOpenBoundarySequence_shortExact E j M₀).mono_f
  have eq : s ≫ D.map f = f ≫ t := by
    apply (cancel_mono (D.map (large M₀).f)).mp
    rw [Category.assoc, ← D.map_comp, includeSupports_counit, hsmall, Category.assoc, hlarge,
      ← Category.assoc, includeSupports_counit]
  exact congrArg ModuleCat.Hom.hom (forwardGlobalCohomologyTransport_naturality D (H 1)
    (largeCoefficientSchemeIsoGlobalCohomologyIso E ap 1) s t f eq)

end Katz.FiniteBoundary
