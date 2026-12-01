/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.GeometricOpenSectionsLiftSource

/-! Categorical comparison endpoints preserve the bundled module structures
through universe lifting and shrinking, without concrete scalar-instance
inference for raw linear-equivalence types. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory

/-- Raising the carrier universe of a bundled module. -/
def moduleCatULift {R : Type u} [Ring R] (N : ModuleCat.{u} R) : ModuleCat.{u+1} R :=
  ModuleCat.of R (ULift.{u+1} N)

/-- The entire lifted comparison as a categorical module isomorphism. -/
def ringIsoLiftedModuleIsoOfSource {R S : CommRingCat.{u}} (e : R ≅ S)
    (M : ModuleCat.{u} R) (N : ModuleCat.{u} S) (A : ModuleCat.{u+1} S)
    (s : A ≅ ringIsoLiftedModule e M)
    (h : M ≅ (ModuleCat.restrictScalars e.hom.hom).obj N) :
    A ≅ moduleCatULift N :=
  (ringIsoLiftedModuleEquivOfSource e M N A s h).toModuleIso

theorem ringIsoLiftedModuleIsoOfSource_down {R S : CommRingCat.{u}} (e : R ≅ S)
    (M : ModuleCat.{u} R) (N : ModuleCat.{u} S) (A : ModuleCat.{u+1} S)
    (s : A ≅ ringIsoLiftedModule e M)
    (h : M ≅ (ModuleCat.restrictScalars e.hom.hom).obj N) (x : A) :
    ((ringIsoLiftedModuleIsoOfSource e M N A s h).hom x).down =
      h.hom (s.hom x).down := rfl

/-- Compose a proved small-to-large section equivalence with two categorical
comparisons and remove the final universe lift, all over abstract modules. -/
def smallModuleIsoOfLiftedComparison {R : Type u} [Ring R]
    (A N : ModuleCat.{u} R) (B C : ModuleCat.{u+1} R)
    (s : A ≃ₗ[R] B) (e : B ≅ C) (h : C ≅ moduleCatULift N) : A ≅ N :=
  (s.trans (e.toLinearEquiv.trans
    (h.toLinearEquiv.trans (ULift.moduleEquiv : ULift.{u+1} N ≃ₗ[R] N)))).toModuleIso

theorem smallModuleIsoOfLiftedComparison_hom_apply {R : Type u} [Ring R]
    (A N : ModuleCat.{u} R) (B C : ModuleCat.{u+1} R)
    (s : A ≃ₗ[R] B) (e : B ≅ C) (h : C ≅ moduleCatULift N) (x : A) :
    (smallModuleIsoOfLiftedComparison A N B C s e h).hom x =
      (h.hom (e.hom (s x))).down := rfl

end Ladic
