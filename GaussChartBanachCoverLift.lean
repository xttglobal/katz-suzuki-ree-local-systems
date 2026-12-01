/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.CategoryTheory.Sites.CoverLifting
import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck

/-! Cover lifting can be checked on all base changes of generating
families. This uses local character of the topology on the source
and does not require fiber products in either category. -/
namespace Katz.AnalyticSite
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) (J : GrothendieckTopology C)

def testCoverTopology : GrothendieckTopology D where
  sieves X := {S | ∀ (Y : C) (f : F.obj Y ⟶ X), (S.pullback f).functorPullback F ∈ J Y}
  top_mem' _ _ _ := by simp
  pullback_stable' _ _ _ g hs Y f := by rw [← Sieve.pullback_comp]; exact hs Y (f ≫ g)
  transitive' _ _ hs R hr Y f := by
    apply J.transitive (hs Y f)
    intro Z k hk
    have good := hr hk Z (𝟙 (F.obj Z))
    change ((R.pullback (F.map k ≫ f)).pullback (𝟙 (F.obj Z))).functorPullback F ∈ J Z at good
    rwa [Sieve.pullback_id,Sieve.pullback_comp,Sieve.functorPullback_pullback] at good

theorem cocontinuous_of_generating_refinements (K : Precoverage D)
    (lift : ∀ {X : D} (R : Presieve X), R ∈ K X → ∀ (Y : C) (f : F.obj Y ⟶ X),
      ((Sieve.generate R).pullback f).functorPullback F ∈ J Y) :
    F.IsCocontinuous J K.toGrothendieck := by
  have lower : K.toGrothendieck ≤ testCoverTopology F J := by
    apply Precoverage.toGrothendieck_le_iff_le_toPrecoverage.mpr
    intro X R h
    exact lift R h
  constructor
  intro X S h
  have sh := lower _ h X (𝟙 (F.obj X))
  rwa [Sieve.pullback_id] at sh

end Katz.AnalyticSite
