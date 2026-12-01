/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.AdditiveInvariantTransport
import ReeCompactCharacterComparison

/-! Finite averaging realizes the character subspace after any additive
module-valued functor. -/
noncomputable section
namespace Katz.CoverCharacter
open Ladic Ladic.SplitInvariant CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

def transportedFixedSubmodule
    {X : Scheme} {L : Type} [Field L] [CharZero L]
    [TopologicalSpace L] [IsTopologicalRing L]
    {G : Type} [Group G] [Fintype G]
    {M : SheafOfModules.{0} (coefficientRing X L)} (ρ : G →* Aut M)
    (F : SheafOfModules.{0} (coefficientRing X L) ⥤ ModuleCat.{1} L) :
    Submodule L (F.obj M) where
  carrier := {x | ∀ g, F.map (ρ g).hom x = x}
  zero_mem' := by intro g; exact map_zero _
  add_mem' hx hy := by intro g; rw [map_add, hx g, hy g]
  smul_mem' c x hx := by intro g; rw [map_smul, hx g]

def transportedInvariantEquiv
    {X : Scheme} {L : Type} [Field L] [CharZero L]
    [TopologicalSpace L] [IsTopologicalRing L]
    {G : Type} [Group G] [Fintype G]
    {M : SheafOfModules.{0} (coefficientRing X L)} (ρ : G →* Aut M)
    (F : SheafOfModules.{0} (coefficientRing X L) ⥤ ModuleCat.{1} L) [F.Additive] :
    F.obj (invariantSheaf ρ) ≃ₗ[L] transportedFixedSubmodule ρ F where
  toFun x := ⟨F.map (invariantSheafι ρ) x, fun g => by
    have h := congrArg F.map (invariantSheafι_fixed ρ g)
    rw [F.map_comp] at h
    exact ConcreteCategory.congr_hom h x⟩
  invFun x := F.map (invariantSheafRetraction ρ) x
  left_inv x := by
    have h := congrArg F.map (invariantSheafι_retraction ρ)
    rw [F.map_comp, F.map_id] at h
    exact ConcreteCategory.congr_hom h x
  right_inv x := by
    apply Subtype.ext
    let t : ModuleCat.of L (ULift.{1} L) ⟶ F.obj M := ModuleCat.ofHom {
      toFun := fun c => c.down • (x : F.obj M)
      map_add' := fun c d => add_smul c.down d.down (x : F.obj M)
      map_smul' := fun c d => mul_smul c d.down (x : F.obj M) }
    have ht (g : G) : t ≫ F.map (ρ g).hom = t := by
      ext c
      change F.map (ρ g).hom (c.down • (x : F.obj M)) = c.down • (x : F.obj M)
      rw [map_smul, x.property g]
    have ha := additiveInvariantAverage_fixed ρ F t ht
    have hav : F.map (invariantAverage ρ) (x : F.obj M) = x := by
      have h := ConcreteCategory.congr_hom ha (ULift.up (1 : L))
      change F.map (invariantAverage ρ) ((1 : L) • (x : F.obj M)) = (1 : L) • (x : F.obj M) at h
      simpa only [one_smul] using h
    have hr := congrArg F.map (invariantSheafRetraction_ι ρ)
    rw [F.map_comp] at hr
    exact (ConcreteCategory.congr_hom hr (x : F.obj M)).trans hav
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' c x := Subtype.ext (map_smul _ _ _)

end Katz.CoverCharacter
