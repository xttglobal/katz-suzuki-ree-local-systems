/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EtaleProperNativeComparison
import Ladic.ProetaleOpenTorsorRestriction
import Ladic.GlobalConstantAbelianEtaleHOneEquiv

/-! Finite constant torsors on the big étale site have pro-étale
representatives agreeing on every small étale test, including the points
used to detect restriction. -/
noncomputable section
namespace Katz.AnalyticSite
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Ladic Opposite
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1100000

variable (X : Scheme.{0}) (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ)
local notation "I" => Etale.forget X
local notation "J" => smallEtaleTopology X
local notation "K" => Scheme.etaleTopology.over X
local notation "F" => (ellAdicFiniteConstantSystem X ℓ).obj (op r)
local notation "Λ" => AddCommGrpCat.of (ULift.{1} (ZMod (ℓ^r)))
local instance bigSiteGrothendieck : IsGrothendieckAbelian.{1} (Sheaf K Ab.{1}) := by
  have : EssentiallySmall.{1} (Over X) := inferInstance
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _
local instance smallCocontinuous : (I).IsCocontinuous J K := by
  letI : (I).LocallyCoverDense K := Scheme.locallyCoverDense_of_le X (P := @AlgebraicGeometry.Etale) le_rfl
  exact inferInstanceAs ((I).IsCocontinuous ((I).restrictedTopology K) K)
local instance smallContinuous : (I).IsContinuous J K := by
  letI : (I).LocallyCoverDense K := Scheme.locallyCoverDense_of_le X (P := @AlgebraicGeometry.Etale) le_rfl
  letI : PreservesFiniteLimits I := inferInstanceAs (PreservesFiniteLimits (MorphismProperty.Over.forget _ _ _))
  letI : RepresentablyFlat I := flat_of_preservesFiniteLimits _
  rw [Functor.isContinuous_iff_coverPreserving]
  exact (I).coverPreserving_restrictedTopology K

theorem bigTorsor_native_representative (P : AbelianSheafTorsor ((constantSheaf K Ab.{1}).obj Λ)) :
    ∃ x : (F).H.{1} 1, Nonempty ((((etaleToProetale X).sheafPushforwardContinuous (Type 1) J (ProEt.topology X)).obj (sheafH1FiberTorsor F x).carrier) ≅
      (((I).sheafPushforwardContinuous (Type 1) J K).obj P.carrier)) := by
  let E := globalEtaleRestrictedConstantAbelianGroup X F
  let g : E ≅ ((I).sheafPushforwardContinuous Ab.{1} J K).obj ((constantSheaf K Ab.{1}).obj Λ) :=
    (globalEtaleAbelianRestrictionConstantIso X).app Λ ≪≫
    ((I).pushforwardContinuousSheafificationCompatibility Ab.{1} J K).app ((Functor.const (Over X)ᵒᵖ).obj Λ)
  let Q := (P.precompose I).restrictIso g
  let hF := constantAbelianSheaf_underlying_isConstant X Λ
  obtain ⟨x,hx⟩ := globalConstantAbelianEtaleHOneRestriction_surjective X hF (sheafH1TorsorClass E Q)
  let P' := globalEtaleRestrictedConstantAbelianTorsor X hF (sheafH1FiberTorsor F x)
  have h : sheafH1TorsorClass E P' = sheafH1TorsorClass E Q := hx
  obtain ⟨a⟩ := (sheafH1TorsorClass_eq_iff E P' Q).mp h
  exact ⟨x,⟨a.toIso⟩⟩

end Katz.AnalyticSite
