/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GeometricLiteralConstantSections
import NativeBigEtaleGeometricSites
import ReeCohomologyFiniteOpen
import Ladic.ProetaleIntegerPullbackCoherence
import Ladic.EllAdicFiniteConstantNormalization

/-! Geometric pullback on the pro-étale site of an open subscheme agrees
with the original pullback on finite cohomology. Both coefficient morphisms
are identified by their value on the specified constant sections. -/
noncomputable section
namespace Katz.AnalyticSite
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry AlgebraicGeometry.Scheme Ladic Opposite
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 750000
set_option Elab.async false
variable {X Y : Scheme.{0}} (j : Y ⟶ X) [IsOpenImmersion j]
local notation "J" => ProEt.topology Y
local notation "K" => ProEt.topology X
local notation "U" => proetaleCompose j
local notation "N" => proetaleAbInverseImage j
local notation "T" => reductionInverseImage U J K Ab.{1}
local notation "adj" => proetaleAbInverseImageAdjunction j
local notation "restAdj" => nativeProetaleRestrictionDirectImageAdjunction j
local notation "Z" => AddCommGrpCat.of (ULift.{1} ℤ)
local notation "resIso" => nativeProetaleRestrictionInverseImageIso j
local notation "geomIso" => literalRestrictionGeometricIso U J K
local notation "norm(" Λ ")" => literalRestrictionConstantIso U J K Λ

def nativeGeometricOpenInverseImageIso : N ≅ T := resIso ≪≫ geomIso

theorem nativeRestrictionTranspose_constant (Λ : Ab.{1}) (V : X.ProEtᵒᵖ) (a : Λ) :
    ((adj).homEquiv _ _ ((resIso).hom.app ((constantSheaf K Ab.{1}).obj Λ) ≫ (norm(Λ)).hom)).hom.app V
        ((toSheafify K ((Functor.const X.ProEtᵒᵖ).obj Λ)).app V a) =
      (toSheafify J ((Functor.const Y.ProEtᵒᵖ).obj Λ)).app ((proetaleBaseChange j).op.obj V) a := by
  let F := (constantSheaf K Ab.{1}).obj Λ
  let R := (proetaleBaseChange j).sheafPushforwardContinuous Ab.{1} K J
  have ht : (adj).homEquiv _ _ ((resIso).hom.app F ≫ (norm(Λ)).hom) =
      (restAdj).unit.app F ≫ R.map (norm(Λ)).hom := by
    rw [Adjunction.homEquiv_naturality_right]
    dsimp only [nativeProetaleRestrictionInverseImageIso]
    rw [Adjunction.homEquiv_leftAdjointUniq_hom_app (adj) (restAdj)]
  rw [ht]
  let w := (proetaleBaseChange j).op.obj V
  let q := ((nativeProetaleComposeBaseChangeAdjunction j).counit.app V.unop).op
  let A := (toSheafify K ((Functor.const X.ProEtᵒᵖ).obj Λ))
  change (norm(Λ)).hom.hom.app w (((restAdj).unit.app F).hom.app V (A.app V a)) = _
  rw [nativeProetaleRestrictionUnit_component j F V.unop]
  have h := ConcreteCategory.congr_hom (A.naturality q) a
  change A.app ((U).op.obj w) a = F.obj.map q (A.app V a) at h
  exact (congrArg ((norm(Λ)).hom.hom.app w) h.symm).trans (literalRestrictionConstant_section U J K Λ w a)

theorem nativeGeometricOpen_integer :
    (proetaleAbInverseImageIntegerIso j).hom = (resIso).hom.app ((constantSheaf K Ab.{1}).obj Z) ≫ (norm(Z)).hom := by
  apply ((adj).homEquiv _ _).injective
  apply integerSheafHom_ext
  intro V
  exact (proetaleIntegerTranspose_one j V).trans ((nativeRestrictionTranspose_constant j Z V (ULift.up (1 : ℤ))).symm)

variable (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ)
local notation "Λ" => AddCommGrpCat.of (ULift.{1} (ZMod (ℓ^r)))
local notation "F" => (ellAdicFiniteConstantSystem X ℓ).obj (op r)
theorem nativeGeometricOpen_finite :
    ellAdicFiniteInverseImageMap j ℓ r = (resIso).hom.app F ≫ (norm(Λ)).hom := by
  apply ((adj).homEquiv _ _).injective
  rw [ellAdicFiniteInverseImageMap_transpose]
  apply Sheaf.hom_ext
  apply sheafify_hom_ext K _ _ (((proetaleBaseChange j).sheafPushforwardContinuous Ab.{1} K J).obj ((ellAdicFiniteConstantSystem Y ℓ).obj (op r))).property
  apply NatTrans.ext
  funext V
  ext a
  exact (ellAdicFiniteBaseChange_constant ℓ r j V a).trans (nativeRestrictionTranspose_constant j Λ V a).symm

private theorem inverseNormalization {C : Type*} [Category* C] {X₀ X₁ X₂ : C}
    (u : X₀ ≅ X₁) (a : X₀ ≅ X₂) (d : X₁ ≅ X₂) (h : a.hom = u.hom ≫ d.hom) :
    a.inv ≫ u.hom = d.inv := by
  apply (cancel_mono d.hom).mp
  rw [Category.assoc,← h,a.inv_hom_id,d.inv_hom_id]

theorem nativeGeometricOpen_cohomology (i : ℕ) (x : (F).H.{1} i) :
    ellAdicFiniteCohomologyPullback j ℓ r i x = geometricCohomology U J K Λ i x := by
  letI : (T).IsLeftAdjoint := (reductionAdjunction U J K Ab.{1}).isLeftAdjoint
  letI : (T).Additive := Functor.additive_of_preserves_binary_products T
  let O := nativeGeometricOpenInverseImageIso j
  let a := (proetaleAbInverseImageIntegerIso j)
  letI := Katz.FiniteCoefficients.finiteInverseImageMap_open_isIso j ℓ r
  let b := asIso (ellAdicFiniteInverseImageMap j ℓ r)
  let d := reductionConstantIso U J K Ab.{1}
  have hz : a.hom = O.hom.app _ ≫ d.hom.app Z := nativeGeometricOpen_integer j
  have hf : b.hom = O.hom.app _ ≫ d.hom.app Λ := nativeGeometricOpen_finite j ℓ r
  exact transportExt_iso (N) (T) O a b (d.app Z) (d.app Λ)
    (inverseNormalization (O.app _) a (d.app Z) hz) (inverseNormalization (O.app _) b (d.app Λ) hf) x
end Katz.AnalyticSite
