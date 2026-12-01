/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ChartSpecializationCohomology
import EtaleProperNativeComparison
import Ladic.EllAdicHOneFiniteLimitInterface

/-! Naturality of the native and analytic ordinary restriction maps in
the coefficients, including reduction between successive finite levels. -/
noncomputable section
namespace Katz.AnalyticSite
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Ladic Opposite
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
set_option maxRecDepth 6000
variable {C D : Type 1} [Category.{0} C] [Category.{0} D] (G : C ⥤ D)
    (J : GrothendieckTopology C) (K : GrothendieckTopology D) [G.IsCocontinuous J K]
local instance generalSheafGrothendieck : IsGrothendieckAbelian.{1} (Sheaf J Ab.{1}) := by
  have : EssentiallySmall.{1} C := inferInstance
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _
local notation "F" => reductionInverseImage G J K Ab.{1}
def geometricCohomologyNat (i : ℕ) :
    constantSheaf K Ab.{1} ⋙ Sheaf.functorH.{1,1} K i ⟶
      constantSheaf J Ab.{1} ⋙ Sheaf.functorH.{1,1} J i := by
  letI : (F).IsLeftAdjoint := (reductionAdjunction G J K Ab.{1}).isLeftAdjoint
  letI : (F).Additive := Functor.additive_of_preserves_binary_products F
  let TK := constantSheaf K Ab.{1}
  let TJ := constantSheaf J Ab.{1}
  let Z := AddCommGrpCat.of (ULift.{1} ℤ)
  let X := TK.obj Z
  let e := reductionConstantIso G J K Ab.{1}
  let m : extFunctorObj X i ⟶ F ⋙ extFunctorObj ((F).obj X) i := {
    app := fun Y => AddCommGrpCat.ofHom ((F).mapExtAddHom X Y i)
    naturality := fun {Y Y'} f => by
      ext x
      change (x.comp (Ext.mk₀ f) (add_zero i)).mapExactFunctor F =
        (x.mapExactFunctor F).comp (Ext.mk₀ ((F).map f)) (add_zero i)
      rw [Ext.mapExactFunctor_comp,Ext.mapExactFunctor_mk₀] }
  let pre := (extFunctor i).map (e.inv.app Z).op
  exact Functor.whiskerLeft TK m ≫ Functor.whiskerLeft (TK ⋙ F) pre ≫
    Functor.whiskerRight e.hom (extFunctorObj (TJ.obj Z) i)

theorem geometricCohomologyNat_apply (i : ℕ) (Λ : Ab.{1}) (x) :
    ((geometricCohomologyNat G J K i).app Λ) x = geometricCohomology G J K Λ i x := rfl

variable (P : Scheme.{0})
local notation "Jₚ" => Scheme.etaleTopology.over P
local notation "Hₚ" => constantSheaf Jₚ Ab.{1} ⋙ Sheaf.functorH.{1,1} Jₚ 1
local notation "Cyc(" m ")" => AddCommGrpCat.of (ULift.{1} (ZMod m))
theorem nativeFiniteBigEtaleHOne_naturality (ℓ : ℕ) [Fact ℓ.Prime] (r t : ℕ)
    (f : Cyc(ℓ^r) ⟶ Cyc(ℓ^t)) (x : ellAdicFiniteHOne P ℓ r) :
    nativeFiniteBigEtaleHOne P ℓ t (Sheaf.H.map ((constantSheaf (Scheme.ProEt.topology P) Ab.{1}).map f) 1 x) =
      (Hₚ).map f (nativeFiniteBigEtaleHOne P ℓ r x) := by
  let e := smallBigEtaleConstants P 1
  change e.hom.app _ (globalFiniteCyclicLiteralEtaleHOneAddEquiv P _ _) =
    (Hₚ).map f (e.hom.app _ (globalFiniteCyclicLiteralEtaleHOneAddEquiv P _ x))
  rw [globalFiniteCyclicLiteralEtaleHOneAddEquiv_naturality P _ _ f x]
  exact ConcreteCategory.congr_hom (e.hom.naturality f) _
end Katz.AnalyticSite
