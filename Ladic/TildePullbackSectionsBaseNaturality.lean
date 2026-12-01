/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Ladic.TildePullbackSectionsBaseNaturalityUnit
public import Ladic.TildePullbackSectionsFiniteProjective

/-! Naturality, in the target scheme, of the scalar-extension comparison. The
map on tensor sections is literally Γ(h) tensor the identity. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open AlgebraicGeometry CategoryTheory Opposite TensorProduct
open scoped ChangeOfRings

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X Y : Scheme.{u}} {R : CommRingCat.{u}} (h : Y ⟶ X) (f : X ⟶ Spec R)

/-- The restriction of regular functions, respecting the affine base. -/
def affineMapSectionAlgebraMap :
    affineMapSectionAlgebra f →ₐ[R] affineMapSectionAlgebra (h ≫ f) where
  __ := h.appTop.hom
  commutes' r := by
    change h.appTop (f.appTop ((Scheme.ΓSpecIso R).inv r)) =
      (h ≫ f).appTop ((Scheme.ΓSpecIso R).inv r)
    exact congrArg (fun k => k ((Scheme.ΓSpecIso R).inv r))
      (Scheme.Hom.comp_appTop h f).symm

/-- The canonical comparison in tensor notation, before imposing finite
projectivity. -/
def tildePullbackTensorSectionsComparison (M : ModuleCat.{u} R) :
    ModuleCat.of (affineMapSectionAlgebra f) ((affineMapSectionAlgebra f) ⊗[R] M) ⟶
      (SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).obj
        ((Scheme.Modules.pullback f).obj (tilde M)) := by
  letI : Algebra R Γ(X, ⊤) := (affineMapSectionRingHom f).toAlgebra
  exact (scalarExtensionTensorIso R Γ(X, ⊤) M).hom ≫
    (tildePullbackSectionsComparison f).app M

/-- The normalization of the canonical tensor map on its module generators. -/
theorem tildePullbackTensorSectionsComparison_one_tmul (M : ModuleCat.{u} R) (m : M) :
    tildePullbackTensorSectionsComparison f M ((1 : affineMapSectionAlgebra f) ⊗ₜ[R] m) =
      (tildePullbackSectionsAdjunction f).unit.app M m := by
  exact congrArg (fun k => k m) (tildePullbackSectionsComparison_homEquiv f M)

/-- The comparison sends a tensor to scalar times the geometric unit section. -/
theorem tildePullbackTensorSectionsComparison_tmul (M : ModuleCat.{u} R)
    (a : affineMapSectionAlgebra f) (m : M) :
    tildePullbackTensorSectionsComparison f M (a ⊗ₜ[R] m) =
      (let v : ((Scheme.Modules.pullback f).obj (tilde M)).val.obj (op ⊤) :=
        (tildePullbackSectionsAdjunction f).unit.app M m
       a • v) := by
  have ht : a ⊗ₜ[R] m =
      a • ((1 : affineMapSectionAlgebra f) ⊗ₜ[R] m) := by
    simp [TensorProduct.smul_tmul', smul_eq_mul]
  calc
    _ = a • tildePullbackTensorSectionsComparison f M
        ((1 : affineMapSectionAlgebra f) ⊗ₜ[R] m) :=
      (congrArg (fun z => tildePullbackTensorSectionsComparison f M z) ht).trans
        ((tildePullbackTensorSectionsComparison f M).hom.map_smul a _)
    _ = _ := congrArg (fun z :
      ((Scheme.Modules.pullback f).obj (tilde M)).val.obj (op ⊤) => a • z)
        (tildePullbackTensorSectionsComparison_one_tmul f M m)

/-- Target-scheme naturality for all modules, with no invertibility hypothesis.
The geometric map is the adjunction restriction and pullback composition. -/
theorem tildePullbackTensorSectionsComparison_baseNaturality (M : ModuleCat.{u} R)
    (t : (affineMapSectionAlgebra f) ⊗[R] M) :
    geometricPullbackSectionsRestriction h f M (tildePullbackTensorSectionsComparison f M t) =
      tildePullbackTensorSectionsComparison (h ≫ f) M
        (TensorProduct.map (affineMapSectionAlgebraMap h f).toLinearMap LinearMap.id t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add t s ht hs => simp only [map_add, ht, hs]
  | tmul a m =>
    let ρ := geometricPullbackSectionsRestriction h f M
    let v : ((Scheme.Modules.pullback f).obj (tilde M)).val.obj (op ⊤) :=
      (tildePullbackSectionsAdjunction f).unit.app M m
    let r : ((Scheme.Modules.pullback (h ≫ f)).obj (tilde M)).val.obj (op ⊤) := ρ v
    let w : ((Scheme.Modules.pullback (h ≫ f)).obj (tilde M)).val.obj (op ⊤) :=
      (tildePullbackSectionsAdjunction (h ≫ f)).unit.app M m
    have hsmul : ρ (a • v) =
        h.appTop a • r :=
      ρ.hom.map_smul a v
    calc
      _ = ρ (a • v) := congrArg (fun z => ρ z)
        (tildePullbackTensorSectionsComparison_tmul f M a m)
      _ = h.appTop a • r := hsmul
      _ = h.appTop a • w :=
        congrArg (fun z :
          ((Scheme.Modules.pullback (h ≫ f)).obj (tilde M)).val.obj (op ⊤) => h.appTop a • z)
          (geometricPullbackSectionsRestriction_unit_apply h f M m)
      _ = tildePullbackTensorSectionsComparison (h ≫ f) M
          ((affineMapSectionAlgebraMap h f a) ⊗ₜ[R] m) :=
        (tildePullbackTensorSectionsComparison_tmul (h ≫ f) M
          (affineMapSectionAlgebraMap h f a) m).symm
      _ = _ := rfl

/-- The verified finite-projective isomorphism respects geometric restriction.
This is the sectionwise compatibility required on the pro-etale site. -/
theorem tildePullbackTensorSectionsIso_baseNaturality (M : ModuleCat.{u} R)
    [Module.Finite R M] [Module.Projective R M]
    (t : (affineMapSectionAlgebra f) ⊗[R] M) :
    geometricPullbackSectionsRestriction h f M ((tildePullbackTensorSectionsIso f M).hom t) =
      (tildePullbackTensorSectionsIso (h ≫ f) M).hom
        (TensorProduct.map (affineMapSectionAlgebraMap h f).toLinearMap LinearMap.id t) :=
  tildePullbackTensorSectionsComparison_baseNaturality h f M t

end Ladic
