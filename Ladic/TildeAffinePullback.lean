/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Arbitrary affine pullback of the tilde sheaf

The affine pushforward/global-sections comparison follows from the
structural-module pushforward comparison in Mathlib, evaluated at the
whole space. Uniqueness of left adjoints then identifies structural
pullback of the tilde sheaf with tilde of scalar extension.
-/

@[expose] public noncomputable section

universe u
namespace Ladic
open AlgebraicGeometry CategoryTheory Opposite

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {R S : CommRingCat.{u}} (f : R ⟶ S)

/-- Global sections of the structural pushforward along an affine scheme
map are restriction of scalars of the original global sections. -/
def affinePushforwardGlobalSectionsIso :
    Scheme.Modules.pushforward (Spec.map f) ⋙ moduleSpecΓFunctor (R := R) ≅
      moduleSpecΓFunctor (R := S) ⋙ ModuleCat.restrictScalars f.hom := by
  let E : TopCat.Sheaf (ModuleCat R) (Spec R) ⥤ ModuleCat R :=
    TopCat.Sheaf.forget _ _ ⋙ (evaluation _ _).obj (op ⊤)
  refine Functor.isoWhiskerRight (pushforwardCompModulesSpecToSheafIso f) E ≪≫ ?_
  let h : (⊤ : (Spec S).Opens) =
      (TopologicalSpace.Opens.map (Spec.map f).base).obj (⊤ : (Spec R).Opens) := by simp
  refine NatIso.ofComponents (fun N =>
    (ModuleCat.restrictScalars f.hom).mapIso
      ((modulesSpecToSheaf.obj N).obj.mapIso (eqToIso h).op)) ?_
  intro N N' t
  let α := (modulesSpecToSheaf.map t).hom
  change (ModuleCat.restrictScalars f.hom).map (α.app _) ≫
      (ModuleCat.restrictScalars f.hom).map ((modulesSpecToSheaf.obj N').obj.map _) =
    (ModuleCat.restrictScalars f.hom).map ((modulesSpecToSheaf.obj N).obj.map _) ≫
      (ModuleCat.restrictScalars f.hom).map (α.app _)
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (fun k => (ModuleCat.restrictScalars f.hom).map k)
    (α.naturality (eqToIso h).op.hom).symm

/-- The structural pullback of tilde agrees naturally with tilde of
scalar extension along every commutative-ring map. -/
def tildeAffinePullbackIso :
    tilde.functor R ⋙ Scheme.Modules.pullback (Spec.map f) ≅
      ModuleCat.extendScalars f.hom ⋙ tilde.functor S :=
  Adjunction.leftAdjointUniq
    (((tilde.adjunction (R := R)).comp
      (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f))).ofNatIsoRight
        (affinePushforwardGlobalSectionsIso f))
    ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} f.hom).comp
      (tilde.adjunction (R := S)))

/-- Objectwise form of the affine pullback comparison. -/
def tildeAffinePullbackAppIso (M : ModuleCat.{u} R) :
    (Scheme.Modules.pullback (Spec.map f)).obj (tilde M) ≅
      tilde ((ModuleCat.extendScalars f.hom).obj M) :=
  (tildeAffinePullbackIso f).app M

end Ladic
