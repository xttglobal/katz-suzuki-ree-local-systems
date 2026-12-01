/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde

/-! The canonical scalar-extension comparison with sections of a geometric
pullback. This is defined for every module and every map to an affine scheme. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open AlgebraicGeometry CategoryTheory Opposite

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X : Scheme.{u}} {R : CommRingCat.{u}} (f : X ⟶ Spec R)

/-- The map from the affine base ring to regular functions on the target. -/
def affineMapSectionRingHom : R →+* Γ(X, ⊤) :=
  ((Scheme.ΓSpecIso R).inv ≫ f.appTop).hom

/-- The global sections of the pushforward have precisely the restricted scalar
action induced by the given scheme map. -/
def affinePushforwardSectionsIso :
    Scheme.Modules.pushforward f ⋙ moduleSpecΓFunctor (R := R) ≅
      SheafOfModules.evaluation X.ringCatSheaf (op ⊤) ⋙
        ModuleCat.restrictScalars (affineMapSectionRingHom f) := by
  refine NatIso.ofComponents (fun N => LinearEquiv.toModuleIso
    (X₁ := (moduleSpecΓFunctor (R := R)).obj ((Scheme.Modules.pushforward f).obj N))
    (X₂ := (ModuleCat.restrictScalars (affineMapSectionRingHom f)).obj
      ((SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).obj N))
    { __ := AddEquiv.refl (N.presheaf.obj (op ⊤))
      map_smul' := fun r x => ?_ }) ?_
  · let m : N.val.obj (op ⊤) := x
    change (f.appTop ((Spec R).presheaf.map (𝟙 (op ⊤)) ((Scheme.ΓSpecIso R).inv r)) • m :
        N.val.obj (op ⊤)) =
      (f.appTop ((Scheme.ΓSpecIso R).inv r) • m : N.val.obj (op ⊤))
    rw [(Spec R).presheaf.map_id]
    rfl
  · intro N N' t
    ext x
    rfl

/-- The geometric adjunction, with its right adjoint identified using the
section ring map, rather than a stipulated scalar comparison. -/
def tildePullbackSectionsAdjunction :
    tilde.functor R ⋙ Scheme.Modules.pullback f ⊣
      SheafOfModules.evaluation X.ringCatSheaf (op ⊤) ⋙
        ModuleCat.restrictScalars (affineMapSectionRingHom f) :=
  ((tilde.adjunction (R := R)).comp (Scheme.Modules.pullbackPushforwardAdjunction f)).ofNatIsoRight
    (affinePushforwardSectionsIso f)

/-- The canonical natural transformation from extension of scalars to global
sections of geometric pullback. It is the scalar-adjoint transpose of the
geometric adjunction unit. Naturality holds for every R-linear map. -/
def tildePullbackSectionsComparison :
    ModuleCat.extendScalars (affineMapSectionRingHom f) ⟶
      tilde.functor R ⋙ Scheme.Modules.pullback f ⋙
        SheafOfModules.evaluation X.ringCatSheaf (op ⊤) where
  app M := ((ModuleCat.extendRestrictScalarsAdj.{u,u,u}
    (affineMapSectionRingHom f)).homEquiv _ _).symm
      ((tildePullbackSectionsAdjunction f).unit.app M)
  naturality {M N} g := by
    let a := ModuleCat.extendRestrictScalarsAdj.{u,u,u} (affineMapSectionRingHom f)
    let b := tildePullbackSectionsAdjunction f
    let H := tilde.functor R ⋙ Scheme.Modules.pullback f ⋙
      SheafOfModules.evaluation X.ringCatSheaf (op ⊤)
    exact (a.homEquiv_naturality_left_symm g (b.unit.app N)).symm.trans
      ((congrArg ((a.homEquiv M (H.obj N)).symm) (b.unit.naturality g)).trans
        (a.homEquiv_naturality_right_symm (b.unit.app M) (H.map g)))

/-- Identifies this natural map by its adjoint, fixing its canonical
normalization before the finite-free isomorphism argument. -/
theorem tildePullbackSectionsComparison_homEquiv (M : ModuleCat.{u} R) :
    (ModuleCat.extendRestrictScalarsAdj.{u,u,u} (affineMapSectionRingHom f)).homEquiv _ _
      ((tildePullbackSectionsComparison f).app M) =
      (tildePullbackSectionsAdjunction f).unit.app M :=
  Equiv.apply_symm_apply _ _

end Ladic
