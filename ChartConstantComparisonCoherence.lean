/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ChartInverseImageCoherence
import ReeGaussianGeometricComposition

/-! Constant-sheaf comparison commutes with composition of the site
functors and with natural isomorphisms of those functors. -/
noncomputable section
namespace Katz.AnalyticSite
open CategoryTheory CategoryTheory.Limits Opposite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false
set_option maxHeartbeats 700000
variable {C D E : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} E]
variable (u : C ⥤ D) (v : D ⥤ E) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (H : GrothendieckTopology E) [u.IsCocontinuous J K] [v.IsCocontinuous K H]
local notation "A" => Ab.{1}
local notation "I₁" => reductionInverseImage u J K A
local notation "I₂" => reductionInverseImage v K H A
local notation "I₃" => reductionInverseImage (u ⋙ v) J H A
local notation "C₁" => reductionConstantIso u J K A
local notation "C₂" => reductionConstantIso v K H A
local notation "C₃" => reductionConstantIso (u ⋙ v) J H A
local notation "P(" X ")" => (Functor.const Eᵒᵖ).obj X
local notation "Q(" X ")" => (Functor.const Dᵒᵖ).obj X
local notation "T" => (presheafToSheaf J A)

theorem geometricInverseImageComp_constants [(u ⋙ v).IsCocontinuous J H] (X : A) :
    (C₃).inv.app X ≫ (geometricInverseImageCompIso u v J K H).inv.app ((constantSheaf H A).obj X) =
      (C₁).inv.app X ≫ (I₁).map ((C₂).inv.app X) := by
  let a := Functor.whiskerLeft v.op (toSheafify H P(X))
  change (reductionSheafificationIso (u ⋙ v) J H A).inv.app P(X) ≫
      (reductionSheafificationIso u J K A).inv.app (v.op ⋙ sheafify H P(X)) =
    (reductionSheafificationIso u J K A).inv.app Q(X) ≫
      (I₁).map ((reductionSheafificationIso v K H A).inv.app P(X))
  simp only [reductionSheafificationIso_inv_app]
  change (T).map (Functor.whiskerLeft u.op a) ≫ (T).map (Functor.whiskerLeft u.op (toSheafify K _)) =
    (T).map (Functor.whiskerLeft u.op (toSheafify K _)) ≫ (T).map (Functor.whiskerLeft u.op (((presheafToSheaf K A).map a).hom))
  rw [← Functor.map_comp,← Functor.map_comp,← Functor.whiskerLeft_comp,← Functor.whiskerLeft_comp]
  exact congrArg (fun z => (T).map (Functor.whiskerLeft u.op z)) ((sheafificationAdjunction K A).unit.naturality a)

variable {u} {u' : C ⥤ D} [u'.IsCocontinuous J K] (e : u ≅ u')
local notation "I'" => reductionInverseImage u' J K A

def inverseImageFunctorIso : I' ≅ I₁ :=
  NatIso.ofComponents (fun F => (presheafToSheaf J A).mapIso (Functor.isoWhiskerRight (NatIso.op e) F.obj))
    (fun {F G} f => by
      change (T).map _ ≫ (T).map _ = (T).map _ ≫ (T).map _
      rw [← Functor.map_comp,← Functor.map_comp]
      apply congrArg (T).map
      apply NatTrans.ext
      funext U
      exact (f.hom.naturality ((e.hom.app U.unop).op)).symm)

theorem inverseImageFunctorIso_constants (X : A) :
    (reductionConstantIso u' J K A).inv.app X ≫ (inverseImageFunctorIso J K e).hom.app ((constantSheaf K A).obj X) =
      (C₁).inv.app X := by
  change (reductionSheafificationIso u' J K A).inv.app Q(X) ≫
      (T).map (Functor.whiskerRight (NatTrans.op e.hom) (sheafify K Q(X))) =
    (reductionSheafificationIso u J K A).inv.app Q(X)
  rw [reductionSheafificationIso_inv_app,reductionSheafificationIso_inv_app,← Functor.map_comp]
  apply congrArg (T).map
  apply NatTrans.ext
  funext U
  have eq := (toSheafify K Q(X)).naturality (e.hom.app U.unop).op
  exact eq.symm.trans (Category.id_comp _)

end Katz.AnalyticSite
