/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiPointSectionCompositionSource
import SuzukiGeometricInertiaAction

/-! The action of geometric-point automorphisms and its compatibility
with a change of base follow from the coefficient adjunctions. -/
noncomputable section
namespace Suzuki.PointCoherence
open CategoryTheory AlgebraicGeometry Ladic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 650000
set_option maxRecDepth 2500
variable (E : Type) [Field E] [TopologicalSpace E] [IsTopologicalRing E]
local notation "P" => largeCoefficientPullback E
local notation "Γc" => largeCoefficientGlobalSections E

private theorem triangle {W X Y Z : Scheme.{0}} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z)
    (fg : W ⟶ Y) (gh : X ⟶ Z) (fgh : W ⟶ Z)
    (a : f ≫ g = fg) (b : g ≫ h = gh) (c : f ≫ gh = fgh) (d : fg ≫ h = fgh)
    (M : SheafOfModules.{1} (largeCoefficientRing Z E)) :
    (pullComp E f g fg a).hom.app ((P h).obj M) ≫ (pullComp E fg h fgh d).hom.app M =
      (P f).map ((pullComp E g h gh b).hom.app M) ≫ (pullComp E f gh fgh c).hom.app M := by
  have t := congr_app (congrArg Iso.hom (pullComp_assoc E f g h fg gh fgh a b c d)) M
  simpa only [Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app, Iso.symm_hom,
    Functor.associator_inv_app, Category.id_comp] using t

theorem pointAction_comp {X S : Scheme.{0}} (b : X ⟶ S) (f g fg : X ⟶ X)
    (a : f ≫ g = fg) (hf : f ≫ b = b) (hg : g ≫ b = b) (hfg : fg ≫ b = b)
    (M : SheafOfModules.{1} (largeCoefficientRing S E)) :
    (pointSectionsAction E b g hg).app M ≫ (pointSectionsAction E b f hf).app M =
      (pointSectionsAction E b fg hfg).app M := by
  let A := (P b).obj M
  let mg := (pullComp E g b b hg).hom.app M
  let mf := (pullComp E f b b hf).hom.app M
  let mfg := (pullComp E fg b b hfg).hom.app M
  let t := (pullComp E f g fg a).hom.app A
  have ht : t ≫ mfg = (P f).map mg ≫ mf := triangle E f g b fg b b a hg hf hfg M
  simp only [pointAction_app]
  change ((pullSections E g).app A ≫ (Γc X).map mg) ≫
    (pullSections E f).app A ≫ (Γc X).map mf = (pullSections E fg).app A ≫ (Γc X).map mfg
  rw [Category.assoc, (pullSections E f).naturality_assoc mg]
  change _ ≫ _ ≫ (Γc X).map ((P f).map mg) ≫ (Γc X).map mf = _
  rw [← Functor.map_comp, ← ht, Functor.map_comp]
  exact (reassoc_of% (pullSections_comp E f g fg a A)) _

theorem pointPullbackCoherence (L : Type) [NormedField L] : GrossMonodromy.PointSectionPullbackCoherence L := by
  intro Ω _ _ X Y f x y h M s hs hy
  let Γ₀ := largeCoefficientGlobalSections L (Spec (.of Ω))
  let P₀ := largeCoefficientPullback L s.hom
  let m := (pullComp L x f y h).hom.app M
  let u := (pullComp L s.hom x x hs).hom.app ((largeCoefficientPullback L f).obj M)
  let v := (pullComp L s.hom y y hy).hom.app M
  have ht : u ≫ m = P₀.map m ≫ v := triangle L s.hom x f x y y hs h hy h M
  simp only [pointAction_app]
  change ((pullSections L s.hom).app _ ≫ Γ₀.map u) ≫ Γ₀.map m =
    Γ₀.map m ≫ (pullSections L s.hom).app _ ≫ Γ₀.map v
  rw [Category.assoc, (pullSections L s.hom).naturality_assoc m]
  change _ ≫ Γ₀.map u ≫ Γ₀.map m = _ ≫ Γ₀.map (P₀.map m) ≫ Γ₀.map v
  rw [← Functor.map_comp, ← Functor.map_comp, ht]
  rfl

private theorem pointAction_isIso {X Y : Scheme.{0}} (b : X ⟶ Y) (u : X ≅ X)
    (h : u.hom ≫ b = b) (M : SheafOfModules.{1} (largeCoefficientRing Y E)) :
    IsIso ((pointSectionsAction E b u.hom h).app M) := by
  letI := largeCoefficientSchemeIsoPullback_isEquivalence E u
  let a := largeCoefficientPullbackAdjunction E u.hom
  let G := largeCoefficientGlobalSections E X
  let N := (largeCoefficientPullback E b).obj M
  let t := (pullComp E u.hom b b h).app M
  letI : IsIso (a.unit.app N) := by infer_instance
  rw [pointAction_app]
  change IsIso ((G.map (a.unit.app N) ≫
    (largeCoefficientPushforwardGlobalSectionsIso E u.hom).hom.app _) ≫ G.map t.hom)
  infer_instance

theorem geometricPointTransport : InertiaPoint.GeometricPointTransport := by
  intro K F L _ _ _ _ _ _ _ S b M hb
  let V := (pointSections L b).obj M
  let r (σ : F ≃ₐ[K] F) : V ⟶ V := (pointSectionsAction L b (InertiaPoint.specAut σ) (hb σ)).app M
  have hcomp (σ τ : F ≃ₐ[K] F) : r τ ≫ r σ = r (σ * τ) := by
    have h : InertiaPoint.specAut σ ≫ InertiaPoint.specAut τ = InertiaPoint.specAut (σ * τ) := by
      change Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp]
      rfl
    exact pointAction_comp L b _ _ _ h (hb σ) (hb τ) (hb (σ * τ)) M
  have hr : IsIso (r 1) := pointAction_isIso L b
    (Scheme.Spec.mapIso (1 : F ≃ₐ[K] F).toRingEquiv.toCommRingCatIso.op) (hb 1) M
  letI := hr
  have hid : r 1 = 𝟙 _ := by
    apply (cancel_epi (r 1)).mp
    simpa only [one_mul, Category.comp_id] using hcomp 1 1
  refine ⟨{ toFun := fun σ => (r σ).hom
            map_one' := congrArg ModuleCat.Hom.hom hid
            map_mul' := fun σ τ => congrArg ModuleCat.Hom.hom (hcomp σ τ).symm }, fun _ => rfl⟩

end Suzuki.PointCoherence
