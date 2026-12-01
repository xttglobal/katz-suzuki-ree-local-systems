/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IdealSheafModule
public import Ladic.EffectiveCartierDivisorData
public import Mathlib.RingTheory.Flat.TorsionFree

/-! Local frames of the Cartier ideal module sheaf. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry TopologicalSpace
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens)
  (g : Γ(X, U.1)) (hg : g ∈ I.ideal U)

def idealSheafModuleLocalSection (V : Over U.1) :
    (idealSheafModule I).val.obj (.op V.left) :=
  ⟨X.presheaf.map V.hom.op g, by
    change (I.subschemeι.app V.left) (X.presheaf.map V.hom.op g) = 0
    have h := ConcreteCategory.congr_hom (I.subschemeι.naturality V.hom.op) g
    simp only [CommRingCat.comp_apply] at h
    rw [h]
    have hgk : (I.subschemeι.app U.1) g = 0 := by
      change g ∈ RingHom.ker (I.subschemeι.app U.1).hom
      rw [I.ker_subschemeι_app U]
      exact hg
    simp [hgk]⟩

def idealSheafModuleLocalFrame :
    SheafOfModules.unit (X.ringCatSheaf.over U.1) ⟶
      (idealSheafModule I).over U.1 where
  val.app V := ModuleCat.ofHom
    (LinearMap.toSpanSingleton _ _ (idealSheafModuleLocalSection I U g hg V.unop))
  val.naturality {V W} a := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change Γ(X, V.unop.left) at r
    apply Subtype.ext
    symm
    change X.presheaf.map a.unop.left.op
      (r * X.presheaf.map V.unop.hom.op g) =
      X.presheaf.map a.unop.left.op r * X.presheaf.map W.unop.hom.op g
    rw [map_mul]
    congr 1
    rw [← CommRingCat.comp_apply, ← X.presheaf.map_comp]
    congr 2

theorem idealSheafModuleLocalFrame_app (V : Over U.1)
    (r : Γ(X, V.left)) :
    ((idealSheafModuleLocalFrame I U g hg).val.app (.op V) r).val =
      r * X.presheaf.map V.hom.op g := rfl

theorem schemeModule_isIso_of_basis {M N : X.Modules} (f : M ⟶ N)
    {ι : Type*} (B : ι → X.Opens) (hB : Opens.IsBasis (Set.range B))
    (h : ∀ i, IsIso (f.app (B i))) : IsIso f := by
  let α := (SheafOfModules.toSheaf X.ringCatSheaf).map f
  haveI : IsIso α := TopCat.Sheaf.isIso_iff_isIso_basis hB h
  haveI : IsIso ((Scheme.Modules.toPresheaf X).map f) :=
    inferInstanceAs (IsIso ((sheafToPresheaf _ _).map α))
  exact isIso_of_reflects_iso f (Scheme.Modules.toPresheaf X)

end Ladic
