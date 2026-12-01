/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FiniteEtaleCoefficientSheafStalk
public import Ladic.FiniteEtaleNativeContinuousSectionAction
public import Ladic.AssociatedVectorLocal
public import Ladic.TorsorFiberMonodromy
public import Mathlib.AlgebraicGeometry.Noetherian

/-! The real associated coefficient sheaf's original section evaluations
intertwine the fundamental-group action with the finite-torsor monodromy.
The proof uses cover products, continuous sections, and constructed clopen
finite neighborhoods. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Opposite TopologicalSpace
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme.{u}} {Ω K G : Type u} [Field Ω] [IsSepClosed Ω]
  [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
  [Group G] [Finite G]
  (η : Spec (.of Ω) ⟶ X) (U : FiniteEtaleOver X)
  (a : G →* Aut U) (r : ℕ)
  (ρ : G →* ((Fin r → K) ≃L[K] (Fin r → K)))

def finiteEtaleAssociatedProetaleAction : G →* Aut ((finiteEtaleToProetale X).obj U) :=
  (Functor.mapAut U (finiteEtaleToProetale X)).comp a

private def nativeAssociatedPairCover (Y : FiniteEtaleOver X) : FiniteEtaleOver X := by
  letI : IsFinite U.hom := U.prop.1
  letI : Etale U.hom := U.prop.2
  letI : IsFinite Y.hom := Y.prop.1
  letI : Etale Y.hom := Y.prop.2
  exact MorphismProperty.Over.mk ⊤ (pullback.snd U.hom Y.hom ≫ Y.hom)
    ⟨inferInstance, inferInstance⟩

def finiteEtaleFiberPairPoint (Y : FiniteEtaleOver X)
    (p : (finiteEtaleGeometricFiber η).obj U) (q : (finiteEtaleGeometricFiber η).obj Y) :
    Spec (.of Ω) ⟶ pullback U.hom Y.hom :=
  pullback.lift p.val q.val (p.property.trans q.property.symm)

def finiteEtaleFiberProetalePairPoint (Y : FiniteEtaleOver X)
    (p : (finiteEtaleGeometricFiber η).obj U) (q : (finiteEtaleGeometricFiber η).obj Y) :
    Spec (.of Ω) ⟶
      (((finiteEtaleToProetale X).obj U) ⨯ ((finiteEtaleToProetale X).obj Y)).left :=
  finiteEtaleFiberPairPoint η U Y p q ≫
    (proetaleProdIsoPullback ((finiteEtaleToProetale X).obj U)
      ((finiteEtaleToProetale X).obj Y)).inv

private theorem finiteEtaleFiberProetalePairPoint_fst (Y : FiniteEtaleOver X)
    (p : (finiteEtaleGeometricFiber η).obj U) (q : (finiteEtaleGeometricFiber η).obj Y) :
    finiteEtaleFiberProetalePairPoint η U Y p q ≫
      (prod.fst : ((finiteEtaleToProetale X).obj U) ⨯
        ((finiteEtaleToProetale X).obj Y) ⟶ _).left = p.val := by
  let P := proetaleProdIsoPullback ((finiteEtaleToProetale X).obj U)
    ((finiteEtaleToProetale X).obj Y)
  have hP : P.inv ≫ (prod.fst : ((finiteEtaleToProetale X).obj U) ⨯
      ((finiteEtaleToProetale X).obj Y) ⟶ _).left = pullback.fst U.hom Y.hom := by
    calc
      _ = P.inv ≫ (P.hom ≫ pullback.fst U.hom Y.hom) :=
        congrArg (fun f => P.inv ≫ f)
          (proetaleProdIsoPullback_hom_fst _ _).symm
      _ = _ := by rw [← Category.assoc, P.inv_hom_id, Category.id_comp]
  change (finiteEtaleFiberPairPoint η U Y p q ≫ P.inv) ≫ _ = _
  rw [Category.assoc, hP]
  exact pullback.lift_fst _ _ _

private theorem finiteEtaleFiberProetalePairPoint_snd (Y : FiniteEtaleOver X)
    (p : (finiteEtaleGeometricFiber η).obj U) (q : (finiteEtaleGeometricFiber η).obj Y) :
    finiteEtaleFiberProetalePairPoint η U Y p q ≫
      (prod.snd : ((finiteEtaleToProetale X).obj U) ⨯
        ((finiteEtaleToProetale X).obj Y) ⟶ _).left = q.val := by
  let P := proetaleProdIsoPullback ((finiteEtaleToProetale X).obj U)
    ((finiteEtaleToProetale X).obj Y)
  have hP : P.inv ≫ (prod.snd : ((finiteEtaleToProetale X).obj U) ⨯
      ((finiteEtaleToProetale X).obj Y) ⟶ _).left = pullback.snd U.hom Y.hom := by
    calc
      _ = P.inv ≫ (P.hom ≫ pullback.snd U.hom Y.hom) :=
        congrArg (fun f => P.inv ≫ f)
          (proetaleProdIsoPullback_hom_snd _ _).symm
      _ = _ := by rw [← Category.assoc, P.inv_hom_id, Category.id_comp]
  change (finiteEtaleFiberPairPoint η U Y p q ≫ P.inv) ≫ _ = _
  rw [Category.assoc, hP]
  exact pullback.lift_snd _ _ _

/-- Evaluation is on the associated coefficient sheaf section and
original geometric cover points, through the product chart. -/
def finiteEtaleAssociatedVectorGeometricEvaluation
    (p : (finiteEtaleGeometricFiber η).obj U) (Y : FiniteEtaleOver X)
    (q : (finiteEtaleGeometricFiber η).obj Y)
    (s : (associatedVectorSheaf r (finiteEtaleAssociatedProetaleAction U a) ρ).val.obj
      (op ((finiteEtaleToProetale X).obj Y))) : Fin r → K :=
  associatedVectorSection r (finiteEtaleAssociatedProetaleAction U a) ρ
    ((finiteEtaleToProetale X).obj Y) s
      (finiteEtaleFiberProetalePairPoint η U Y p q default)

private theorem finiteEtaleFiberPairPoint_action
    (α : FiniteEtaleFundamentalGroup η) (Y : FiniteEtaleOver X)
    (p : (finiteEtaleGeometricFiber η).obj U) (q : (finiteEtaleGeometricFiber η).obj Y) :
    let W := nativeAssociatedPairCover U Y
    let w : (finiteEtaleGeometricFiber η).obj W :=
      ⟨finiteEtaleFiberPairPoint η U Y p q, by
        change pullback.lift p.val q.val _ ≫ (pullback.snd U.hom Y.hom ≫ Y.hom) = η
        rw [← Category.assoc, pullback.lift_snd]
        exact q.property⟩
    (α.hom.app W w).val = finiteEtaleFiberPairPoint η U Y (α.hom.app U p) (α.hom.app Y q) := by
  dsimp only
  let W := nativeAssociatedPairCover U Y
  let w : (finiteEtaleGeometricFiber η).obj W :=
    ⟨finiteEtaleFiberPairPoint η U Y p q, by
      change pullback.lift p.val q.val _ ≫ (pullback.snd U.hom Y.hom ≫ Y.hom) = η
      rw [← Category.assoc, pullback.lift_snd]
      exact q.property⟩
  let f : W ⟶ U := MorphismProperty.Over.homMk (pullback.fst U.hom Y.hom)
    pullback.condition
  let g : W ⟶ Y := MorphismProperty.Over.homMk (pullback.snd U.hom Y.hom) rfl
  have hf : (finiteEtaleGeometricFiber η).map f w = p :=
    Subtype.ext (pullback.lift_fst _ _ _)
  have hg : (finiteEtaleGeometricFiber η).map g w = q :=
    Subtype.ext (pullback.lift_snd _ _ _)
  have hfst := ConcreteCategory.congr_hom (α.hom.naturality f) w
  have hsnd := ConcreteCategory.congr_hom (α.hom.naturality g) w
  change α.hom.app U ((finiteEtaleGeometricFiber η).map f w) =
    (finiteEtaleGeometricFiber η).map f (α.hom.app W w) at hfst
  change α.hom.app Y ((finiteEtaleGeometricFiber η).map g w) =
    (finiteEtaleGeometricFiber η).map g (α.hom.app W w) at hsnd
  rw [hf] at hfst
  rw [hg] at hsnd
  apply pullback.hom_ext
  · exact (congrArg Subtype.val hfst).symm.trans (pullback.lift_fst _ _ _).symm
  · exact (congrArg Subtype.val hsnd).symm.trans (pullback.lift_snd _ _ _).symm

private theorem finiteEtaleFiberPairPoint_deck
    (Y : FiniteEtaleOver X) (g : G)
    (p : (finiteEtaleGeometricFiber η).obj U) (q : (finiteEtaleGeometricFiber η).obj Y) :
    finiteEtaleFiberProetalePairPoint η U Y p q ≫
      (prod.map (finiteEtaleAssociatedProetaleAction U a g).inv
        (𝟙 ((finiteEtaleToProetale X).obj Y))).left =
    finiteEtaleFiberProetalePairPoint η U Y
      ((finiteEtaleGeometricFiber η).map (a g).inv p) q := by
  let P := proetaleProdIsoPullback ((finiteEtaleToProetale X).obj U)
    ((finiteEtaleToProetale X).obj Y)
  apply (cancel_mono P.hom).mp
  apply pullback.hom_ext
  · have hp : P.hom ≫ pullback.fst ((finiteEtaleToProetale X).obj U).hom
        ((finiteEtaleToProetale X).obj Y).hom =
        (prod.fst : ((finiteEtaleToProetale X).obj U) ⨯
          ((finiteEtaleToProetale X).obj Y) ⟶ _).left :=
      proetaleProdIsoPullback_hom_fst _ _
    simp only [Category.assoc, hp]
    have h := congrArg (fun f => f.left)
      (prod.map_fst (finiteEtaleAssociatedProetaleAction U a g).inv
        (𝟙 ((finiteEtaleToProetale X).obj Y)))
    change (prod.map (finiteEtaleAssociatedProetaleAction U a g).inv
      (𝟙 ((finiteEtaleToProetale X).obj Y))).left ≫
      (prod.fst : ((finiteEtaleToProetale X).obj U) ⨯
        ((finiteEtaleToProetale X).obj Y) ⟶ _).left =
      (prod.fst : ((finiteEtaleToProetale X).obj U) ⨯
        ((finiteEtaleToProetale X).obj Y) ⟶ _).left ≫
        (finiteEtaleAssociatedProetaleAction U a g).inv.left at h
    rw [h, ← Category.assoc, finiteEtaleFiberProetalePairPoint_fst,
      finiteEtaleFiberProetalePairPoint_fst]
    rfl
  · have hp : P.hom ≫ pullback.snd ((finiteEtaleToProetale X).obj U).hom
        ((finiteEtaleToProetale X).obj Y).hom =
        (prod.snd : ((finiteEtaleToProetale X).obj U) ⨯
          ((finiteEtaleToProetale X).obj Y) ⟶ _).left :=
      proetaleProdIsoPullback_hom_snd _ _
    simp only [Category.assoc, hp]
    have h := congrArg (fun f => f.left)
      (prod.map_snd (finiteEtaleAssociatedProetaleAction U a g).inv
        (𝟙 ((finiteEtaleToProetale X).obj Y)))
    change (prod.map (finiteEtaleAssociatedProetaleAction U a g).inv
      (𝟙 ((finiteEtaleToProetale X).obj Y))).left ≫
      (prod.snd : ((finiteEtaleToProetale X).obj U) ⨯
        ((finiteEtaleToProetale X).obj Y) ⟶ _).left =
      (prod.snd : ((finiteEtaleToProetale X).obj U) ⨯
        ((finiteEtaleToProetale X).obj Y) ⟶ _).left ≫
        (𝟙 Y.left) at h
    rw [h, ← Category.assoc, finiteEtaleFiberProetalePairPoint_snd,
      finiteEtaleFiberProetalePairPoint_snd]
    exact Category.comp_id _

/-- Coefficient-section evaluations intertwine the original fundamental
group and the produced original torsor quotient. -/
theorem finiteEtaleAssociatedVectorGeometricEvaluation_nativeAction
    (p : (finiteEtaleGeometricFiber η).obj U)
    (he : Function.Bijective (fun g : G =>
      (finiteEtaleGeometricFiber η).map (a g).hom p))
    (α : FiniteEtaleFundamentalGroup η) (Y : FiniteEtaleOver X)
    [IsAffine (pullback U.hom Y.hom)] [NoetherianSpace (pullback U.hom Y.hom : Scheme.{u})]
    (q : (finiteEtaleGeometricFiber η).obj Y)
    (s : (associatedVectorSheaf r (finiteEtaleAssociatedProetaleAction U a) ρ).val.obj
      (op ((finiteEtaleToProetale X).obj Y))) :
    finiteEtaleAssociatedVectorGeometricEvaluation η U a r ρ p Y (α.hom.app Y q) s =
      ρ (torsorFiberMonodromy (finiteEtaleGeometricFiber η) U a p he α)
        (finiteEtaleAssociatedVectorGeometricEvaluation η U a r ρ p Y q s) := by
  let W := nativeAssociatedPairCover U Y
  let w : (finiteEtaleGeometricFiber η).obj W :=
    ⟨finiteEtaleFiberPairPoint η U Y p q, by
      change pullback.lift p.val q.val _ ≫ (pullback.snd U.hom Y.hom ≫ Y.hom) = η
      rw [← Category.assoc, pullback.lift_snd]
      exact q.property⟩
  let P := proetaleProdIsoPullback ((finiteEtaleToProetale X).obj U)
    ((finiteEtaleToProetale X).obj Y)
  let t : C((pullback U.hom Y.hom : Scheme.{u}), Fin r → K) :=
    (associatedVectorSection r (finiteEtaleAssociatedProetaleAction U a) ρ
      ((finiteEtaleToProetale X).obj Y) s).comp P.inv.base.hom
  letI : IsAffine W.left := show IsAffine (pullback U.hom Y.hom : Scheme.{u}) from inferInstance
  letI : NoetherianSpace W.left :=
    show NoetherianSpace (pullback U.hom Y.hom : Scheme.{u}) from inferInstance
  have hkeep := finiteEtaleNativeContinuousSection_action η α W t w
  have hpair := finiteEtaleFiberPairPoint_action η U α Y p q
  change t ((α.hom.app W w).val default) =
    t (finiteEtaleFiberPairPoint η U Y p q default) at hkeep
  rw [hpair] at hkeep
  let g := torsorFiberMonodromy (finiteEtaleGeometricFiber η) U a p he α
  let e := torsorFiberEquiv (finiteEtaleGeometricFiber η) U a p he
  have hg : (finiteEtaleGeometricFiber η).map (a g).inv p = α.hom.app U p := by
    calc
      _ = e g⁻¹ := by
        change (finiteEtaleGeometricFiber η).map (a g).inv p =
          (finiteEtaleGeometricFiber η).map (a g⁻¹).hom p
        rw [map_inv]
        rfl
      _ = _ := by
        change e (((e.symm (α.hom.app U p))⁻¹)⁻¹) = α.hom.app U p
        rw [inv_inv, e.apply_symm_apply]
  have hdeck := finiteEtaleFiberPairPoint_deck η U a Y g p (α.hom.app Y q)
  rw [hg] at hdeck
  have hs := congrArg (fun f => f
    (finiteEtaleFiberProetalePairPoint η U Y p (α.hom.app Y q) default))
    (associatedVectorSection_equivariance r (finiteEtaleAssociatedProetaleAction U a) ρ
      ((finiteEtaleToProetale X).obj Y) s g)
  change ρ g ((associatedVectorSection r (finiteEtaleAssociatedProetaleAction U a) ρ
    ((finiteEtaleToProetale X).obj Y) s)
      ((prod.map (finiteEtaleAssociatedProetaleAction U a g).inv
        (𝟙 ((finiteEtaleToProetale X).obj Y))).left
          (finiteEtaleFiberProetalePairPoint η U Y p (α.hom.app Y q) default))) = _ at hs
  have hpoint := congrArg (fun f => f default) hdeck
  rw [Scheme.Hom.comp_apply] at hpoint
  rw [hpoint] at hs
  change ρ g (t (finiteEtaleFiberPairPoint η U Y (α.hom.app U p) (α.hom.app Y q) default)) =
    t (finiteEtaleFiberPairPoint η U Y p (α.hom.app Y q) default) at hs
  exact hs.symm.trans (congrArg (ρ g) hkeep)

end Ladic
