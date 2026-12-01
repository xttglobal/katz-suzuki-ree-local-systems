/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.GeometricOpenSectionsLift

/-! Compose the source-module identification before specializing to schemes,
so linear-equivalence scalar instances are compared only on abstract modules. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {R S : CommRingCat.{u}} (e : R ≅ S)
  (M : ModuleCat.{u} R) (N : ModuleCat.{u} S)

/-- Apply the lifted comparison after a source-module isomorphism. -/
def ringIsoLiftedModuleEquivOfSource (A : ModuleCat.{u+1} S)
    (s : A ≅ ringIsoLiftedModule e M)
    (h : M ≅ (ModuleCat.restrictScalars e.hom.hom).obj N) :
    A ≃ₗ[S] ULift.{u+1} N :=
  s.toLinearEquiv.trans (ringIsoLiftedModuleEquiv e M N h)

/-- The concrete forward map is recorded without unfolding the composed
linear equivalence or its inverse during geometric specialization. -/
theorem ringIsoLiftedModuleEquivOfSource_down (A : ModuleCat.{u+1} S)
    (s : A ≅ ringIsoLiftedModule e M)
    (h : M ≅ (ModuleCat.restrictScalars e.hom.hom).obj N) (x : A) :
    (ringIsoLiftedModuleEquivOfSource e M N A s h x).down =
      h.hom (s.hom x).down := rfl

end Ladic
