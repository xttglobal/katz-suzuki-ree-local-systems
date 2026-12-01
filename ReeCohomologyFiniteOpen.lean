/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeProetaleOpenChartCohomologyRestriction
import Ladic.EllAdicFiniteCohomologyPullback
import ReeCohomologyDisjointAbelian

/-! The finite constant-coefficient geometric pullback along an open
immersion agrees with restriction to its pro-étale chart. -/
noncomputable section
namespace Katz.FiniteCoefficients
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry AlgebraicGeometry.Scheme Ladic Opposite
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
variable {X Y : Scheme.{0}} (j : Y ⟶ X) [IsOpenImmersion j] (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ)
local notation "L" => nativeProetaleAbelianRestrictionFunctor (ProEt.mk j)
local notation "R" => (proetaleBaseChange j).sheafPushforwardContinuous Ab.{1} (ProEt.topology X) (ProEt.topology Y)
local notation "F" => (ellAdicFiniteConstantSystem X ℓ).obj (op r)
local notation "G" => (ellAdicFiniteConstantSystem Y ℓ).obj (op r)

def restrictedFiniteIso : (L).obj F ≅ G :=
  (L).mapIso (ellAdicFiniteCoefficientIso X ℓ (op r)) ≪≫
    (Iso.refl _) ≪≫ (ellAdicFiniteCoefficientIso Y ℓ (op r)).symm

theorem finiteRestrictionUnit_transpose :
    (nativeProetaleRestrictionDirectImageAdjunction j).unit.app F ≫
      (R).map (restrictedFiniteIso j ℓ r).hom = ellAdicFiniteBaseChange j ℓ r := by
  let adj := nativeProetaleRestrictionDirectImageAdjunction j
  let e := ellAdicFiniteCoefficientIso X ℓ (op r)
  let d := ellAdicFiniteCoefficientIso Y ℓ (op r)
  have hc : adj.unit.app _ = continuousCoefficientAbBaseChange j (ULift.{1} (ZMod (ℓ^r))) := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext V
    obtain ⟨V⟩ := V
    rw [nativeProetaleRestrictionUnit_component]
    rfl
  change adj.unit.app F ≫ (R).map ((L).map e.hom ≫ 𝟙 _ ≫ d.inv) = e.hom ≫ _ ≫ (R).map d.inv
  simp only [Category.id_comp,Functor.map_comp]
  rw [← Category.assoc]
  have h := adj.unit.naturality e.hom
  change e.hom ≫ adj.unit.app _ = adj.unit.app F ≫ (R).map ((L).map e.hom) at h
  rw [← h,Category.assoc]
  exact congrArg (fun m => e.hom ≫ m ≫ (R).map d.inv) hc

theorem finiteInverseImageMap_open_eq :
    ellAdicFiniteInverseImageMap j ℓ r =
      (nativeProetaleRestrictionInverseImageIso j).hom.app F ≫ (restrictedFiniteIso j ℓ r).hom := by
  apply ((proetaleAbInverseImageAdjunction j).homEquiv _ _).injective
  rw [ellAdicFiniteInverseImageMap_transpose,Adjunction.homEquiv_naturality_right]
  dsimp only [nativeProetaleRestrictionInverseImageIso]
  rw [Adjunction.homEquiv_leftAdjointUniq_hom_app
    (proetaleAbInverseImageAdjunction j) (nativeProetaleRestrictionDirectImageAdjunction j)]
  exact (finiteRestrictionUnit_transpose j ℓ r).symm

instance finiteInverseImageMap_open_isIso : IsIso (ellAdicFiniteInverseImageMap j ℓ r) := by
  rw [finiteInverseImageMap_open_eq j ℓ r]
  infer_instance

theorem finiteOpenRaw_zero_iff (n : ℕ) (x : (F).H n) :
    ellAdicFiniteCohomologyPullback j ℓ r n x = 0 ↔ proetaleCohomologyPullback j F n x = 0 := by
  let e := asIso (ellAdicFiniteInverseImageMap j ℓ r)
  have h (y : ((proetaleAbInverseImage j).obj F).H n) :
      Sheaf.H.map e.inv n (Sheaf.H.map e.hom n y) = y := by
    rw [← Sheaf.H.map_comp_apply, Iso.hom_inv_id,Sheaf.H.map_id_apply]
  constructor
  · intro hz
    change Sheaf.H.map e.hom n _ = 0 at hz
    rw [← h (proetaleCohomologyPullback j F n x),hz,map_zero]
  · intro hz
    change Sheaf.H.map e.hom n _ = 0
    rw [hz,map_zero]

theorem finiteCoproduct_joint_zero {I : Type} [Fintype I] (P : I → Scheme) (n : ℕ)
    (x : ((ellAdicFiniteConstantSystem (∐ P) ℓ).obj (op r)).H n)
    (hx : ∀ i, ellAdicFiniteCohomologyPullback (Sigma.ι P i) ℓ r n x = 0) : x = 0 := by
  let M := (ellAdicFiniteConstantSystem (∐ P) ℓ).obj (op r)
  let e := sheafCohomologyRightDerivedSectionsAddEquiv (ProEt.topology (∐ P))
    (proetaleIdentityIsTerminal (∐ P)) M n
  apply e.injective
  rw [map_zero]
  apply disjointDerived_jointly P M n
  intro i
  let j := Sigma.ι P i
  have h := nativeOpenCohomologyPullback_chartRestriction_square j M n x
  change nativeLiteralOpenCohomologyChartDerivedAddEquiv j M n (Sheaf.H.map ((nativeProetaleRestrictionInverseImageIso j).hom.app M) n
    (proetaleCohomologyPullback j M n x)) = _ at h
  rw [(finiteOpenRaw_zero_iff j ℓ r n x).mp (hx i),map_zero,map_zero] at h
  exact h.symm

end Katz.FiniteCoefficients
