/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.StrictHenselianNativeAbCohomology
import Ladic.ExtOneLeftExactRightAdjointVanishing
import Ladic.ProetaleCohomologyPullback
import Ladic.ProetaleAbelianPushforwardInjectives

/-! Degree-one cohomology of a separably closed point's unchanged
direct-image sheaf vanishes. The exact original inverse-image integer
comparison and adjunction prove this without exactness of direct image
or any higher-direct-image vanishing assumption. -/
noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
  AlgebraicGeometry AlgebraicGeometry.Scheme
universe u

abbrev nativeSepClosedPointAbelianDirectImage
    {X : Scheme.{u}} (K : Type u) [Field K] (i : Spec (CommRingCat.of K) ⟶ X) :
    Sheaf (ProEt.topology (Spec (CommRingCat.of K))) Ab.{u+1} ⥤
      Sheaf (ProEt.topology X) Ab.{u+1} :=
  Functor.sheafPushforwardContinuous (proetaleBaseChange i) Ab.{u+1}
    (ProEt.topology X) (ProEt.topology (Spec (CommRingCat.of K)))

instance nativeSepClosedPointAbelianDirectImage_additive
    {X : Scheme.{u}} (K : Type u) [Field K] (i : Spec (CommRingCat.of K) ⟶ X) :
    (nativeSepClosedPointAbelianDirectImage K i).Additive where
  map_add {_ _ f g} := by
    ext V : 2
    rfl

theorem nativeSepClosedPointDirectImage_HOne_eq_zero
    {X : Scheme.{u}} (K : Type u) [Field K] [IsSepClosed K]
    (i : Spec (CommRingCat.of K) ⟶ X)
    (M : Sheaf (ProEt.topology (Spec (CommRingCat.of K))) Ab.{u+1})
    (x : Sheaf.H.{u+1,u+1} ((nativeSepClosedPointAbelianDirectImage K i).obj M) 1) :
    x = 0 := by
  let L := proetaleAbInverseImage i
  let D := nativeSepClosedPointAbelianDirectImage K i
  let a : L ⊣ D := proetaleAbInverseImageAdjunction i
  letI : D.IsRightAdjoint := a.isRightAdjoint
  let Z := (constantSheaf (ProEt.topology X) Ab.{u+1}).obj
    (AddCommGrpCat.of (ULift.{u+1} ℤ))
  let Z' := (constantSheaf (ProEt.topology (Spec (CommRingCat.of K))) Ab.{u+1}).obj
    (AddCommGrpCat.of (ULift.{u+1} ℤ))
  let e : L.obj Z ≅ Z' := proetaleAbInverseImageIntegerIso i
  have hM : ∀ y : Ext.{u+1} (L.obj Z) M 1, y = 0 := by
    intro y
    let z : Ext.{u+1} Z' M 1 := (Ext.mk₀ e.inv).comp y (zero_add 1)
    haveI : Subsingleton (Sheaf.H.{u+1,u+1} M 1) :=
      sepClosedNativeAbCohomology_succ_subsingleton K M 0
    have hz : z = 0 := Subsingleton.elim _ _
    have h := congrArg (fun t : Ext.{u+1} Z' M 1 =>
      (Ext.mk₀ e.hom).comp t (zero_add 1)) hz
    simpa only [z, Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id,
      Ext.mk₀_id_comp, Ext.comp_zero] using h
  exact extOne_leftExactRightAdjoint_eq_zero L D a Z M hM x
end Ladic
