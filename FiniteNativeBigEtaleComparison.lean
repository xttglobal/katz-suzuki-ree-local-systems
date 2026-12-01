/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CanonicalNativeBigEtale
import ReeGaussianRestrictedNearbyUnit
import Mathlib.CategoryTheory.Adjunction.Triple
import ReeGaussianBigEtaleTorsor

/-! The small étale inverse image factors through the specified big-étale
to pro-étale inverse image. On proper schemes finite degree-one cohomology
and its known abstract order identify the latter map as a bijection. -/
noncomputable section
namespace Katz.AnalyticSite
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
  AlgebraicGeometry.Scheme Ladic Opposite
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 650000

variable (P : Scheme.{0})
local notation "A" => Ab.{1}
local notation "J" => ProEt.topology P
local notation "K" => Scheme.etaleTopology.over P
local notation "S" => smallEtaleTopology P
local notation "G" => ProEt.forget P
local notation "I" => Etale.forget P
local notation "V" => etaleToProetale P
local notation "F" => reductionInverseImage G J K A
local notation "B" => (I).sheafPullback A S K
local notation "R" => (I).sheafPushforwardContinuous A S K
local notation "W" => (G).sheafPushforwardCocontinuous A J K
local notation "U" => (V).sheafPushforwardContinuous A S J
local notation "L" => (V).sheafPullback A S J
attribute [local instance] smallContinuous smallCocontinuous
local instance smallPreservesFiniteLimits : PreservesFiniteLimits (I) :=
  inferInstanceAs (PreservesFiniteLimits (MorphismProperty.Over.forget _ _ _))
local instance smallFlat : RepresentablyFlat (I) := flat_of_preservesFiniteLimits _

/-- On an étale test, the right Kan extension along the inclusion of
weakly étale tests evaluates on the very same object. -/
def nativeBigEtaleRightFactor : W ⋙ R ≅ U := by
  refine NatIso.ofComponents (fun M => ?_) ?_
  · let e := asIso ((G).op.ranCounit.app M.obj)
    exact ((fullyFaithfulSheafToPresheaf S A).preimageIso
      (Functor.isoWhiskerLeft (V).op e))
  · intro M N f
    apply (sheafToPresheaf S A).map_injective
    apply NatTrans.ext
    funext T
    exact NatTrans.congr_app ((G).op.ranCounit.naturality f.hom) ((V).op.obj T)

/-- The composite of inverse images on the small, big and pro-étale sites
is the ordinary étale inverse image. -/
def nativeBigEtaleLeftFactor : B ⋙ F ≅ L :=
  ((((I).sheafAdjunctionContinuous A S K).comp (reductionAdjunction G J K A)).ofNatIsoRight
    (nativeBigEtaleRightFactor P)).leftAdjointUniq ((V).sheafAdjunctionContinuous A S J)

def nativeSmallBigConstantIso : constantSheaf S A ⋙ B ≅ constantSheaf K A :=
  ((constantSheafAdj S A (terminalIsTerminal (C := P.Etale))).comp
    ((I).sheafAdjunctionContinuous A S K)).leftAdjointUniq
      (constantSheafAdj K A (isLimitOfHasTerminalOfPreservesLimit I))

theorem nativeBigEtaleRestrictedUnit (Λ : A) :
    IsIso (specialSmallNearbyUnit J P G Λ) := by
  let a := (I).sheafAdjunctionContinuous A S K
  let b := reductionAdjunction G J K A
  let d := (V).sheafAdjunctionContinuous A S J
  let t := (⟨a, (I).sheafAdjunctionCocontinuous A S K⟩ :
    Adjunction.Triple B R ((I).sheafPushforwardCocontinuous A S K))
  haveI : IsIso a.unit :=
    t.isIso_unit_iff_isIso_counit.mpr (restrictionCocontinuous_counitIso I S K)
  letI (M : Sheaf S A) : IsIso (d.unit.app M) :=
    globalEtaleAbelianInverseImage_unit_isIso P M
  haveI : IsIso d.unit := NatIso.isIso_of_isIso_app _
  let ff := d.fullyFaithfulLOfIsIsoUnit.ofIso (nativeBigEtaleLeftFactor P).symm
  letI : (B ⋙ F).Full := ff.full
  letI : (B ⋙ F).Faithful := ff.faithful
  let Y := (constantSheaf S A).obj Λ
  haveI compIso : IsIso (a.unit.app Y ≫ (R).map (b.unit.app ((B).obj Y))) := by
    exact (congrArg IsIso (a.comp_unit_app b Y)).mp
      (inferInstance : IsIso ((a.comp b).unit.app Y))
  have unit_eq : (R).map (b.unit.app ((B).obj Y)) =
      inv (a.unit.app Y) ≫ (a.unit.app Y ≫ (R).map (b.unit.app ((B).obj Y))) := by simp
  have hY : IsIso ((R).map (b.unit.app ((B).obj Y))) := by
    rw [unit_eq]
    infer_instance
  let e := (nativeSmallBigConstantIso P).app Λ
  exact (NatTrans.isIso_app_iff_of_iso (Functor.whiskerRight b.unit R) e).mp hY

/-- The pullback on constant degree-one cohomology is injective for
every scheme, with arbitrary discrete abelian coefficients. -/
theorem nativeBigEtaleHOne_injective (Λ : A) :
    Function.Injective (geometricCohomology G J K Λ 1) := by
  letI := nativeBigEtaleRestrictedUnit P Λ
  exact geometricHOne_injective_of_small_nearby_unit J P G Λ

/-- In particular the canonical comparison is a bijection whenever the
finite-coefficient first cohomology groups are finite, as for proper
curves over an algebraically closed field. -/
theorem finiteBigEtaleComparison_of_finite (ℓ : ℕ) [Fact ℓ.Prime]
    (h : ∀ r, Finite (ellAdicFiniteHOne P ℓ r)) : FiniteBigEtaleComparison P ℓ := by
  intro r
  let e := (nativeFiniteBigEtaleHOne P ℓ r).symm.toEquiv
  letI : Finite (((ellAdicFiniteConstantSystem P ℓ).obj (op r)).H.{1} 1) := h r
  letI := Finite.of_equiv _ e.symm
  let inj : Function.Injective (bigEtaleToNativeFinite P ℓ r) :=
    nativeBigEtaleHOne_injective P _
  exact ⟨inj, inj.surjective_of_finite e⟩

end Katz.AnalyticSite
