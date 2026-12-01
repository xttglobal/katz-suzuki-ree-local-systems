/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeLineSectionChartIdeal
public import Ladic.IdealSheafStalk

/-! A section of a line has a principal intrinsic zero ideal on each affine
line chart. The generator is the coordinate of that same section. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem nativeLineSectionPrincipalChart_exists {B : CommRingCat.{u}}
    {Y : Scheme.{u}} (f : Spec B ⟶ Y) [IsOpenImmersion f]
    (M : Y.Modules) (N : (Spec B).Modules)
    (e : (Scheme.Modules.restrictFunctor f).obj M ≅ N)
    (c : N ≅ SheafOfModules.unit (Spec B).ringCatSheaf)
    (s : Γ(M, ⊤)) (I : Y.IdealSheafData)
    (hI : ∀ y, idealSheafStalk I y = nativeGlobalLineSectionZeroIdeal M s y) :
    ∃ (t : Γ(N, ⊤)) (b : B),
      M.presheaf.map (homOfLE (le_top : f ''ᵁ (⊤ : (Spec B).Opens) ≤ ⊤)).op s =
        e.inv.app ⊤ t ∧
      c.hom.app ⊤ t = algebraMap B Γ(Spec B, ⊤) b ∧
      I.comap f = affineIdealSheaf B (Ideal.span {b}) := by
  let r : Γ((Scheme.Modules.restrictFunctor f).obj M, ⊤) :=
    M.presheaf.map (homOfLE le_top).op s
  let t : Γ(N, ⊤) := e.hom.app ⊤ r
  have hres : r = e.inv.app ⊤ t :=
    (nativeModuleIso_inv_hom_apply e ⊤ r).symm
  obtain ⟨b, hb⟩ := (ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso B).inv).surjective (c.hom.app ⊤ t)
  have ht : c.hom.app ⊤ t = algebraMap B Γ(Spec B, ⊤) b := hb.symm
  refine ⟨t, b, hres, ht, ?_⟩
  apply idealSheafData_eq_of_stalks
  intro x
  rw [← idealSheafStalk_comap_open, hI]
  exact (nativeGlobalLineSection_affineIdeal_stalk f M N e c s t b hres ht x).symm

end Ladic
