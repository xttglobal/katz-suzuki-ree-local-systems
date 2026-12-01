/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeGaussianTorsorChart
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.CategoryTheory.Abelian.Basic

/-! The edge-map injectivity in degree one only needs the degree-zero
direct image of the coefficient sheaf. The proof descends a split
extension, using the adjunction on ordinary morphisms and exactness of
the inverse image. -/
noncomputable section
namespace Katz.AnalyticSite
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Ladic Opposite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000
section Abelian
variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
    [HasExt.{1} C] [HasExt.{1} D] (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] {G : D ⥤ C} (adj : F ⊣ G)

theorem mapHom_bijective_of_unit_iso (Y X : C) [IsIso (adj.unit.app Y)] :
    Function.Bijective (fun f : X ⟶ Y => F.map f) := by
  let e : (X ⟶ Y) ≃ (F.obj X ⟶ F.obj Y) := ((asIso (adj.unit.app Y)).homToEquiv (Z := X)).trans (adj.homEquiv X (F.obj Y)).symm
  have he (f : X ⟶ Y) : e f = F.map f := by
    apply (adj.homEquiv X (F.obj Y)).injective
    change (adj.homEquiv X (F.obj Y)) ((adj.homEquiv X (F.obj Y)).symm _) = _
    rw [Equiv.apply_symm_apply,Adjunction.homEquiv_unit]
    exact adj.unit.naturality f
  simpa only [← he] using e.bijective

theorem extOne_zero_of_effaced_of_unit_iso {X Y : C} [IsIso (adj.unit.app Y)]
    (x : Ext.{1} X Y 1) {T : C} (d : T ⟶ X) [Epi d]
    (kill : (Ext.mk₀ d).comp x (zero_add 1) = 0)
    (gone : (x.mapExactFunctor F : Ext.{1} _ _ 1) = 0) : x = 0 := by
  let S := ShortComplex.mk (kernel.ι d) d (kernel.condition d)
  have hS : S.ShortExact := { exact := ShortComplex.exact_kernel d }
  obtain ⟨a,ha⟩ := Ext.contravariant_sequence_exact₃ hS Y x kill (by rfl : 1+0=1)
  let b := Ext.homEquiv₀ a
  have repr : hS.extClass.comp (Ext.mk₀ b) (add_zero 1) = x := by
    rw [Ext.mk₀_homEquiv₀_apply]; exact ha
  rw [← repr,Ext.mapExactFunctor_comp,Ext.mapExactFunctor_extClass,Ext.mapExactFunctor_mk₀] at gone
  obtain ⟨c,hc⟩ := Ext.contravariant_sequence_exact₁ (hS.map_of_exact F) (F.obj Y) (Ext.mk₀ (F.map b)) rfl gone
  change Ext.{1} (F.obj S.X₂) (F.obj Y) 0 at c
  change (Ext.mk₀ (F.map S.f)).comp c (zero_add 0) = Ext.mk₀ (F.map b) at hc
  obtain ⟨t,ht⟩ := (mapHom_bijective_of_unit_iso F adj Y S.X₂).surjective (Ext.homEquiv₀ c)
  have fact : S.f ≫ t = b := by
    apply (mapHom_bijective_of_unit_iso F adj Y S.X₁).injective
    change F.map (S.f ≫ t) = F.map b
    change F.map t = Ext.homEquiv₀ c at ht
    rw [Functor.map_comp,ht]
    apply (Ext.mk₀_bijective _ _).injective
    rw [← Ext.mk₀_comp_mk₀,Ext.mk₀_homEquiv₀_apply]
    exact hc
  rw [← repr,← fact,← Ext.mk₀_comp_mk₀,← Ext.comp_assoc_of_third_deg_zero,hS.extClass_comp,Ext.zero_comp]
end Abelian

variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
    [EnoughInjectives (Sheaf J Ab.{1})] [HasExt.{1} (Sheaf J Ab.{1})]
    {D : Type*} [Category* D] [Abelian D] [HasExt.{1} D]
    (F : Sheaf J Ab.{1} ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {G : D ⥤ Sheaf J Ab.{1}} (adj : F ⊣ G)
theorem sheafHOne_epi_effacement (Y : Sheaf J Ab.{1}) (x : Y.H.{1} 1) :
    ∃ (T : Sheaf J Ab.{1}) (d : T ⟶ (constantSheaf J Ab.{1}).obj (AddCommGrpCat.of (ULift.{1} ℤ))),
      Epi d ∧ (Ext.mk₀ d).comp x (zero_add 1) = 0 := by
  let S := injectiveCokernelSequence Y
  let hS := injectiveCokernelSequence_shortExact Y
  let q := sheafH1PresentationMap Y x
  let d := pullback.snd S.g q
  letI : Epi S.g := hS.epi_g
  letI : Epi d := inferInstanceAs (Epi (pullback.snd S.g q))
  refine ⟨_,d,inferInstance,?_⟩
  have e : (Ext.mk₀ q).comp hS.extClass (zero_add 1) = x := sheafH1PresentationMap_boundary Y x
  rw [← e,Ext.mk₀_comp_mk₀_assoc,← pullback.condition,← Ext.mk₀_comp_mk₀_assoc,hS.comp_extClass,Ext.comp_zero]

theorem sheafHOne_map_zero_of_unit_iso (Y : Sheaf J Ab.{1}) [IsIso (adj.unit.app Y)] (x : Y.H.{1} 1)
    (gone : (x.mapExactFunctor F : Ext.{1} _ _ 1) = 0) : x = 0 := by
  obtain ⟨T,d,hd,kill⟩ := sheafHOne_epi_effacement J Y x
  exact extOne_zero_of_effaced_of_unit_iso F adj x d kill gone

end Katz.AnalyticSite
