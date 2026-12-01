/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeGaussianDegreeZero
import ReeGaussianStrictSpecialization
import ReeGaussianBigEtaleDetection

/-! Only the degree-zero comparison on the small special étale site is
needed to detect the cohomology pullback on the big special étale site.
The argument applies the adjunction and its degree-zero retraction to a
representative extension, then detects its splitting on the small site
at the terminal object. -/
noncomputable section
namespace Katz.AnalyticSite
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry AlgebraicGeometry.Scheme Ladic Opposite
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000

section Abelian
variable {C D E : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D] [Category* E] [Abelian E]
    [HasExt.{1} C] [HasExt.{1} D] [HasExt.{1} E] (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] {G : D ⥤ C} (adj : F ⊣ G)
    (R : C ⥤ E) [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]

theorem extOne_zero_after_restriction {X Y : C} (retract : R.obj (G.obj (F.obj Y)) ⟶ R.obj Y)
    (split : R.map (adj.unit.app Y) ≫ retract = 𝟙 _) (x : Ext.{1} X Y 1) {T : C} (d : T ⟶ X) [Epi d]
    (kill : (Ext.mk₀ d).comp x (zero_add 1) = 0) (gone : (x.mapExactFunctor F : Ext.{1} _ _ 1) = 0) :
    (x.mapExactFunctor R : Ext.{1} _ _ 1) = 0 := by
  let S := ShortComplex.mk (kernel.ι d) d (kernel.condition d)
  have hS : S.ShortExact := { exact := ShortComplex.exact_kernel d }
  obtain ⟨a,ha⟩ := Ext.contravariant_sequence_exact₃ hS Y x kill (by rfl : 1+0=1)
  let b := Ext.homEquiv₀ a
  have repr : hS.extClass.comp (Ext.mk₀ b) (add_zero 1) = x := by rw [Ext.mk₀_homEquiv₀_apply]; exact ha
  rw [← repr,Ext.mapExactFunctor_comp,Ext.mapExactFunctor_extClass,Ext.mapExactFunctor_mk₀] at gone
  obtain ⟨c,hc⟩ := Ext.contravariant_sequence_exact₁ (hS.map_of_exact F) (F.obj Y) (Ext.mk₀ (F.map b)) rfl gone
  change Ext.{1} (F.obj S.X₂) (F.obj Y) 0 at c
  change (Ext.mk₀ (F.map S.f)).comp c (zero_add 0) = Ext.mk₀ (F.map b) at hc
  let g := Ext.homEquiv₀ c
  have fg : F.map S.f ≫ g = F.map b := by
    apply (Ext.mk₀_bijective _ _).injective
    rw [← Ext.mk₀_comp_mk₀,Ext.mk₀_homEquiv₀_apply]
    exact hc
  let t := R.map ((adj.homEquiv _ _) g) ≫ retract
  have fact : R.map S.f ≫ t = R.map b := by
    change R.map S.f ≫ R.map ((adj.homEquiv _ _) g) ≫ retract = _
    have nb : adj.unit.app S.X₁ ≫ G.map (F.map b) = b ≫ adj.unit.app Y := (adj.unit.naturality b).symm
    rw [← Category.assoc,← R.map_comp,← adj.homEquiv_naturality_left,fg,Adjunction.homEquiv_unit,
      nb,R.map_comp,Category.assoc,split]
    exact Category.comp_id (R.map b)
  rw [← repr,Ext.mapExactFunctor_comp,Ext.mapExactFunctor_extClass,Ext.mapExactFunctor_mk₀,← fact,← Ext.mk₀_comp_mk₀]
  exact (hS.map_of_exact R).extClass_comp_assoc _

end Abelian
variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) (X : Scheme.{0})
    (u : C ⥤ Over X)
local notation "K" => Scheme.etaleTopology.over X
local notation "S" => smallEtaleTopology X
local notation "I" => Etale.forget X
attribute [local instance] smallContinuous smallCocontinuous
local instance nearbyGroth (A : Type 1) [Category.{0} A] (T : GrothendieckTopology A) :
    IsGrothendieckAbelian.{1} (Sheaf T Ab.{1}) := by
  have : EssentiallySmall.{1} A := inferInstance
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _
variable [u.IsCocontinuous J (Scheme.etaleTopology.over X)]
local notation "R" => (Etale.forget X).sheafPushforwardContinuous Ab.{1} (smallEtaleTopology X) (Scheme.etaleTopology.over X)
local notation "F" => reductionInverseImage u J (Scheme.etaleTopology.over X) Ab.{1}
local notation "η" => (reductionAdjunction u J (Scheme.etaleTopology.over X) Ab.{1}).unit

/-- The unit on the small special étale site, for the geometric direct
and inverse images on sheaves. Berkovich, *Vanishing cycles for formal
schemes* (1994), Corollary 5.4 in degree zero. -/
def specialSmallNearbyUnit (Λ : Ab.{1}) :=
  (R).map ((η).app ((constantSheaf K Ab.{1}).obj Λ))

theorem geometricHOne_injective_of_small_nearby_unit (Λ : Ab.{1})
    [h : IsSplitMono (specialSmallNearbyUnit J X u Λ)] :
    Function.Injective (geometricCohomology u J K Λ 1) := by
  let Y := (constantSheaf K Ab.{1}).obj Λ
  letI : (R).Additive := { map_add := by intros; rfl }
  letI : (R).IsLeftAdjoint := ((I).sheafAdjunctionCocontinuous Ab.{1} S K).isLeftAdjoint
  letI : (R).IsRightAdjoint := ((I).sheafAdjunctionContinuous Ab.{1} S K).isRightAdjoint
  letI : (F).IsLeftAdjoint := (reductionAdjunction u J K Ab.{1}).isLeftAdjoint
  letI : (F).Additive := Functor.additive_of_preserves_binary_products F
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  let c := reductionConstantIso u J K Ab.{1}
  change ((Ext.mk₀ (c.inv.app _)).comp (x.mapExactFunctor F) (zero_add 1)).comp (Ext.mk₀ (c.hom.app Λ)) (add_zero 1) = 0 at hx
  rw [Katz.FiniteCoefficients.postIso_ext_zero_iff,Katz.FiniteCoefficients.preIso_ext_zero_iff] at hx
  obtain ⟨T,d,hd,kill⟩ := sheafHOne_epi_effacement K Y x
  let z := specialSmallNearbyUnit J X u Λ
  have hr := extOne_zero_after_restriction F (reductionAdjunction u J K Ab.{1}) R
    (retraction z) (IsSplitMono.id z) x d kill hx
  let t := terminalIsTerminal (C := X.Etale)
  have ht : IsTerminal ((I).obj (⊤_ X.Etale)) := isLimitOfHasTerminalOfPreservesLimit I
  exact (globalZero_iff_section ht Y x).mpr ((literalRestriction_zero_iff_torsor_section I S K t Y x).mp hr)

end Katz.AnalyticSite
