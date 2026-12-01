/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FiniteEtaleAssociatedVectorGeometricEvaluation

/-! Identifies the associated coefficient sheaf's finite-etale
section-colimit stalk with its coefficient vector space. Every section germ
reduces to the canonical section on the original torsor, using a produced
clopen finite-etale refinement. -/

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

abbrev finiteEtaleAssociatedVectorCoefficientSheaf :=
  associatedVectorSheaf r (finiteEtaleAssociatedProetaleAction U a) ρ

private def actualAssociatedStalkPairPoint (Y : FiniteEtaleOver X)
    (p : (finiteEtaleGeometricFiber η).obj U) (q : (finiteEtaleGeometricFiber η).obj Y) :
    Spec (.of Ω) ⟶
      (((finiteEtaleToProetale X).obj U) ⨯ ((finiteEtaleToProetale X).obj Y)).left :=
  pullback.lift p.val q.val (p.property.trans q.property.symm) ≫
    (proetaleProdIsoPullback ((finiteEtaleToProetale X).obj U)
      ((finiteEtaleToProetale X).obj Y)).inv

private theorem actualAssociatedStalkPairPoint_fst (Y : FiniteEtaleOver X)
    (p : (finiteEtaleGeometricFiber η).obj U) (q : (finiteEtaleGeometricFiber η).obj Y) :
    actualAssociatedStalkPairPoint η U Y p q ≫
      (prod.fst : ((finiteEtaleToProetale X).obj U) ⨯
        ((finiteEtaleToProetale X).obj Y) ⟶ _).left = p.val := by
  let P := proetaleProdIsoPullback ((finiteEtaleToProetale X).obj U)
    ((finiteEtaleToProetale X).obj Y)
  have hP : P.inv ≫ (prod.fst : ((finiteEtaleToProetale X).obj U) ⨯
      ((finiteEtaleToProetale X).obj Y) ⟶ _).left = pullback.fst U.hom Y.hom := by
    calc
      _ = P.inv ≫ (P.hom ≫ pullback.fst U.hom Y.hom) :=
        congrArg (fun f => P.inv ≫ f) (proetaleProdIsoPullback_hom_fst _ _).symm
      _ = _ := by rw [← Category.assoc, P.inv_hom_id, Category.id_comp]
  change (pullback.lift p.val q.val _ ≫ P.inv) ≫ _ = _
  rw [Category.assoc, hP]
  exact pullback.lift_fst p.val q.val (p.property.trans q.property.symm)

private theorem actualAssociatedStalkPairPoint_snd (Y : FiniteEtaleOver X)
    (p : (finiteEtaleGeometricFiber η).obj U) (q : (finiteEtaleGeometricFiber η).obj Y) :
    actualAssociatedStalkPairPoint η U Y p q ≫
      (prod.snd : ((finiteEtaleToProetale X).obj U) ⨯
        ((finiteEtaleToProetale X).obj Y) ⟶ _).left = q.val := by
  let P := proetaleProdIsoPullback ((finiteEtaleToProetale X).obj U)
    ((finiteEtaleToProetale X).obj Y)
  have hP : P.inv ≫ (prod.snd : ((finiteEtaleToProetale X).obj U) ⨯
      ((finiteEtaleToProetale X).obj Y) ⟶ _).left = pullback.snd U.hom Y.hom := by
    calc
      _ = P.inv ≫ (P.hom ≫ pullback.snd U.hom Y.hom) :=
        congrArg (fun f => P.inv ≫ f) (proetaleProdIsoPullback_hom_snd _ _).symm
      _ = _ := by rw [← Category.assoc, P.inv_hom_id, Category.id_comp]
  change (pullback.lift p.val q.val _ ≫ P.inv) ≫ _ = _
  rw [Category.assoc, hP]
  exact pullback.lift_snd p.val q.val (p.property.trans q.property.symm)

private theorem actualAssociatedStalkPairPoint_natural
    {Y Z : FiniteEtaleOver X} (f : Y ⟶ Z)
    (p : (finiteEtaleGeometricFiber η).obj U)
    (q : (finiteEtaleGeometricFiber η).obj Y)
    (q' : (finiteEtaleGeometricFiber η).obj Z)
    (hq : (finiteEtaleGeometricFiber η).map f q = q') :
    actualAssociatedStalkPairPoint η U Y p q ≫
      (prod.map (𝟙 ((finiteEtaleToProetale X).obj U))
        ((finiteEtaleToProetale X).map f)).left =
      actualAssociatedStalkPairPoint η U Z p q' := by
  let P := proetaleProdIsoPullback ((finiteEtaleToProetale X).obj U)
    ((finiteEtaleToProetale X).obj Z)
  apply (cancel_mono P.hom).mp
  apply pullback.hom_ext
  · have hp : P.hom ≫ pullback.fst ((finiteEtaleToProetale X).obj U).hom
        ((finiteEtaleToProetale X).obj Z).hom =
        (prod.fst : ((finiteEtaleToProetale X).obj U) ⨯
          ((finiteEtaleToProetale X).obj Z) ⟶ _).left :=
      proetaleProdIsoPullback_hom_fst _ _
    simp only [Category.assoc, hp]
    have h := congrArg (fun f => f.left)
      (prod.map_fst (𝟙 ((finiteEtaleToProetale X).obj U))
        ((finiteEtaleToProetale X).map f))
    change (prod.map (𝟙 ((finiteEtaleToProetale X).obj U))
      ((finiteEtaleToProetale X).map f)).left ≫
      (prod.fst : ((finiteEtaleToProetale X).obj U) ⨯
        ((finiteEtaleToProetale X).obj Z) ⟶ _).left =
      (prod.fst : ((finiteEtaleToProetale X).obj U) ⨯
        ((finiteEtaleToProetale X).obj Y) ⟶ _).left ≫ (𝟙 U.left) at h
    rw [h, ← Category.assoc, actualAssociatedStalkPairPoint_fst,
      actualAssociatedStalkPairPoint_fst]
    exact Category.comp_id _
  · have hp : P.hom ≫ pullback.snd ((finiteEtaleToProetale X).obj U).hom
        ((finiteEtaleToProetale X).obj Z).hom =
        (prod.snd : ((finiteEtaleToProetale X).obj U) ⨯
          ((finiteEtaleToProetale X).obj Z) ⟶ _).left :=
      proetaleProdIsoPullback_hom_snd _ _
    simp only [Category.assoc, hp]
    have h := congrArg (fun f => f.left)
      (prod.map_snd (𝟙 ((finiteEtaleToProetale X).obj U))
        ((finiteEtaleToProetale X).map f))
    change (prod.map (𝟙 ((finiteEtaleToProetale X).obj U))
      ((finiteEtaleToProetale X).map f)).left ≫
      (prod.snd : ((finiteEtaleToProetale X).obj U) ⨯
        ((finiteEtaleToProetale X).obj Z) ⟶ _).left =
      (prod.snd : ((finiteEtaleToProetale X).obj U) ⨯
        ((finiteEtaleToProetale X).obj Y) ⟶ _).left ≫ ((finiteEtaleToProetale X).map f).left at h
    rw [h, ← Category.assoc, actualAssociatedStalkPairPoint_snd,
      actualAssociatedStalkPairPoint_snd]
    exact congrArg Subtype.val hq

private theorem actualAssociatedEvaluation_natural
    {Y Z : FiniteEtaleOver X} (f : Y ⟶ Z)
    (p : (finiteEtaleGeometricFiber η).obj U)
    (q : (finiteEtaleGeometricFiber η).obj Y)
    (q' : (finiteEtaleGeometricFiber η).obj Z)
    (hq : (finiteEtaleGeometricFiber η).map f q = q')
    (s : (finiteEtaleAssociatedVectorCoefficientSheaf U a r ρ).val.obj
      (op ((finiteEtaleToProetale X).obj Z))) :
    finiteEtaleAssociatedVectorGeometricEvaluation η U a r ρ p Y q
      ((finiteEtaleAssociatedVectorCoefficientSheaf U a r ρ).val.map
        ((finiteEtaleToProetale X).map f).op s) =
      finiteEtaleAssociatedVectorGeometricEvaluation η U a r ρ p Z q' s := by
  have hn := (associatedVectorSheafι r (finiteEtaleAssociatedProetaleAction U a) ρ).val.naturality
    ((finiteEtaleToProetale X).map f).op
  have hv := CategoryTheory.congr_fun hn s
  change associatedVectorSection r (finiteEtaleAssociatedProetaleAction U a) ρ
    ((finiteEtaleToProetale X).obj Y)
      ((finiteEtaleAssociatedVectorCoefficientSheaf U a r ρ).val.map
        ((finiteEtaleToProetale X).map f).op s) =
    (associatedVectorSection r (finiteEtaleAssociatedProetaleAction U a) ρ
      ((finiteEtaleToProetale X).obj Z) s).comp
        (prod.map (𝟙 ((finiteEtaleToProetale X).obj U))
          ((finiteEtaleToProetale X).map f)).left.base.hom at hv
  have hz := congrArg (fun f => f default)
    (actualAssociatedStalkPairPoint_natural η U f p q q' hq)
  exact (congrArg (fun f => f (actualAssociatedStalkPairPoint η U Y p q default)) hv).trans
    (congrArg (associatedVectorSection r (finiteEtaleAssociatedProetaleAction U a) ρ
      ((finiteEtaleToProetale X).obj Z) s) hz)

/-- Actual-section evaluation forms a cocone on the pointed finite-etale
neighborhood diagram. -/
def finiteEtaleAssociatedVectorStalkEvaluationCocone
    (p : (finiteEtaleGeometricFiber η).obj U) :
    (finiteEtalePresheafStalkDiagram η
      (finiteEtaleCoefficientSheafPresheaf (finiteEtaleAssociatedVectorCoefficientSheaf U a r ρ))).CoconeTypes where
  pt := Fin r → K
  ι j s := finiteEtaleAssociatedVectorGeometricEvaluation η U a r ρ p j.unop.1 j.unop.2 s
  ι_naturality {j j'} f := by
    funext s
    exact actualAssociatedEvaluation_natural η U a r ρ f.unop.val p j'.unop.2 j.unop.2
      (CategoryOfElements.map_snd f.unop) s

def finiteEtaleAssociatedVectorStalkEvaluation
    (p : (finiteEtaleGeometricFiber η).obj U) :
    finiteEtaleCoefficientSheafGeometricStalk η (finiteEtaleAssociatedVectorCoefficientSheaf U a r ρ) →
      (Fin r → K) :=
  (finiteEtalePresheafStalkDiagram η
    (finiteEtaleCoefficientSheafPresheaf (finiteEtaleAssociatedVectorCoefficientSheaf U a r ρ))).descColimitType
      (finiteEtaleAssociatedVectorStalkEvaluationCocone η U a r ρ p)

private theorem actualAssociatedEvaluation_as_graph
    (p : (finiteEtaleGeometricFiber η).obj U) (Y : FiniteEtaleOver X) (b : Y ⟶ U)
    (q : (finiteEtaleGeometricFiber η).obj Y)
    (hb : (finiteEtaleGeometricFiber η).map b q = p)
    (s : (finiteEtaleAssociatedVectorCoefficientSheaf U a r ρ).val.obj
      (op ((finiteEtaleToProetale X).obj Y))) :
    finiteEtaleAssociatedVectorGeometricEvaluation η U a r ρ p Y q s =
      (show C(Y.left, Fin r → K) from
        (associatedVectorEvaluation r (finiteEtaleAssociatedProetaleAction U a) ρ).val.app
          (op (Over.mk ((finiteEtaleToProetale X).map b))) s) (q.val default) := by
  have hz : actualAssociatedStalkPairPoint η U Y p q = q.val ≫
      (prod.lift ((finiteEtaleToProetale X).map b)
        (𝟙 ((finiteEtaleToProetale X).obj Y))).left := by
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
      rw [actualAssociatedStalkPairPoint_fst]
      have h := congrArg (fun f => f.left)
        (prod.lift_fst ((finiteEtaleToProetale X).map b)
          (𝟙 ((finiteEtaleToProetale X).obj Y)))
      change (prod.lift ((finiteEtaleToProetale X).map b)
        (𝟙 ((finiteEtaleToProetale X).obj Y))).left ≫
        (prod.fst : ((finiteEtaleToProetale X).obj U) ⨯
          ((finiteEtaleToProetale X).obj Y) ⟶ _).left =
        ((finiteEtaleToProetale X).map b).left at h
      rw [h]
      exact (congrArg Subtype.val hb).symm
    · have hp : P.hom ≫ pullback.snd ((finiteEtaleToProetale X).obj U).hom
          ((finiteEtaleToProetale X).obj Y).hom =
          (prod.snd : ((finiteEtaleToProetale X).obj U) ⨯
            ((finiteEtaleToProetale X).obj Y) ⟶ _).left :=
        proetaleProdIsoPullback_hom_snd _ _
      simp only [Category.assoc, hp]
      rw [actualAssociatedStalkPairPoint_snd]
      have h := congrArg (fun f => f.left)
        (prod.lift_snd ((finiteEtaleToProetale X).map b)
          (𝟙 ((finiteEtaleToProetale X).obj Y)))
      change (prod.lift ((finiteEtaleToProetale X).map b)
        (𝟙 ((finiteEtaleToProetale X).obj Y))).left ≫
        (prod.snd : ((finiteEtaleToProetale X).obj U) ⨯
          ((finiteEtaleToProetale X).obj Y) ⟶ _).left = (𝟙 Y.left) at h
      rw [h]
      exact (Category.comp_id q.val).symm
  change associatedVectorSection r (finiteEtaleAssociatedProetaleAction U a) ρ
    ((finiteEtaleToProetale X).obj Y) s (actualAssociatedStalkPairPoint η U Y p q default) = _
  rw [hz]
  rfl

variable [IsIso (proetaleDeckMap (finiteEtaleAssociatedProetaleAction U a))]

private def actualAssociatedCanonicalSection (v : Fin r → K) :
    (finiteEtaleAssociatedVectorCoefficientSheaf U a r ρ).val.obj (op ((finiteEtaleToProetale X).obj U)) :=
  ((associatedVectorEvaluation_bijective r (finiteEtaleAssociatedProetaleAction U a) ρ
    (op (Over.mk (𝟙 ((finiteEtaleToProetale X).obj U))))).2
      (ContinuousMap.const ((finiteEtaleToProetale X).obj U).left v)).choose

private theorem actualAssociatedCanonicalSection_evaluation (v : Fin r → K) :
    (associatedVectorEvaluation r (finiteEtaleAssociatedProetaleAction U a) ρ).val.app
      (op (Over.mk (𝟙 ((finiteEtaleToProetale X).obj U))))
      (actualAssociatedCanonicalSection U a r ρ v) =
      ContinuousMap.const ((finiteEtaleToProetale X).obj U).left v :=
  ((associatedVectorEvaluation_bijective r (finiteEtaleAssociatedProetaleAction U a) ρ
    (op (Over.mk (𝟙 ((finiteEtaleToProetale X).obj U))))).2
      (ContinuousMap.const ((finiteEtaleToProetale X).obj U).left v)).choose_spec

private theorem actualAssociatedCanonicalSection_value
    (p : (finiteEtaleGeometricFiber η).obj U) (v : Fin r → K) :
    finiteEtaleAssociatedVectorGeometricEvaluation η U a r ρ p U p
      (actualAssociatedCanonicalSection U a r ρ v) = v := by
  have h := actualAssociatedEvaluation_as_graph η U a r ρ p U (𝟙 U) p
    ((finiteEtaleGeometricFiber η).map_id_apply U p)
    (actualAssociatedCanonicalSection U a r ρ v)
  change _ = (show C(U.left, Fin r → K) from
    (associatedVectorEvaluation r (finiteEtaleAssociatedProetaleAction U a) ρ).val.app
      (op (Over.mk (𝟙 ((finiteEtaleToProetale X).obj U))))
        (actualAssociatedCanonicalSection U a r ρ v)) (p.val default) at h
  rw [actualAssociatedCanonicalSection_evaluation] at h
  exact h

/-- The evaluation is onto the coefficient vector space, by the
constructed canonical section on the original torsor. -/
theorem finiteEtaleAssociatedVectorStalkEvaluation_surjective
    (p : (finiteEtaleGeometricFiber η).obj U) :
    Function.Surjective (finiteEtaleAssociatedVectorStalkEvaluation η U a r ρ p) := by
  intro v
  let D := finiteEtalePresheafStalkDiagram η
    (finiteEtaleCoefficientSheafPresheaf (finiteEtaleAssociatedVectorCoefficientSheaf U a r ρ))
  refine ⟨D.ιColimitType (op ⟨U, p⟩) (actualAssociatedCanonicalSection U a r ρ v), ?_⟩
  exact actualAssociatedCanonicalSection_value η U a r ρ p v

private def actualAssociatedStalkPairCover (Y : FiniteEtaleOver X) : FiniteEtaleOver X := by
  letI : IsFinite U.hom := U.prop.1
  letI : Etale U.hom := U.prop.2
  letI : IsFinite Y.hom := Y.prop.1
  letI : Etale Y.hom := Y.prop.2
  exact MorphismProperty.Over.mk ⊤ (pullback.snd U.hom Y.hom ≫ Y.hom)
    ⟨inferInstance, inferInstance⟩

private theorem actualFiniteEtaleCover_affine [IsAffine X] (Y : FiniteEtaleOver X) :
    IsAffine Y.left := by
  let h : Y.left ⟶ X := Y.hom
  letI : IsFinite h := Y.prop.1
  exact isAffine_of_isAffineHom h

private theorem actualFiniteEtaleCover_noetherian [IsAffine X] [IsNoetherian X]
    (Y : FiniteEtaleOver X) : NoetherianSpace Y.left := by
  let h : Y.left ⟶ X := Y.hom
  letI : IsFinite h := Y.prop.1
  letI : IsAffine Y.left := actualFiniteEtaleCover_affine Y
  letI : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian h
  letI : IsNoetherian Y.left := ⟨⟩
  infer_instance

variable [IsAffine X] [IsNoetherian X]

/-- Every coefficient-sheaf section germ is the germ of its constructed
canonical vector section on the original torsor. -/
private theorem actualAssociatedStalk_section_normalForm
    (p : (finiteEtaleGeometricFiber η).obj U) (Y : FiniteEtaleOver X)
    (q : (finiteEtaleGeometricFiber η).obj Y)
    (s : (finiteEtaleAssociatedVectorCoefficientSheaf U a r ρ).val.obj
      (op ((finiteEtaleToProetale X).obj Y))) :
    let D := finiteEtalePresheafStalkDiagram η
      (finiteEtaleCoefficientSheafPresheaf (finiteEtaleAssociatedVectorCoefficientSheaf U a r ρ))
    D.ιColimitType (op ⟨Y, q⟩) s = D.ιColimitType (op ⟨U, p⟩)
      (actualAssociatedCanonicalSection U a r ρ
        (finiteEtaleAssociatedVectorGeometricEvaluation η U a r ρ p Y q s)) := by
  dsimp only
  let M := finiteEtaleAssociatedVectorCoefficientSheaf U a r ρ
  let F := finiteEtaleToProetale X
  let D := finiteEtalePresheafStalkDiagram η (finiteEtaleCoefficientSheafPresheaf M)
  let E := associatedVectorEvaluation r (finiteEtaleAssociatedProetaleAction U a) ρ
  let v := finiteEtaleAssociatedVectorGeometricEvaluation η U a r ρ p Y q s
  let W := actualAssociatedStalkPairCover U Y
  let f : W ⟶ U := MorphismProperty.Over.homMk (pullback.fst U.hom Y.hom) pullback.condition
  let g : W ⟶ Y := MorphismProperty.Over.homMk (pullback.snd U.hom Y.hom) rfl
  let w : (finiteEtaleGeometricFiber η).obj W :=
    ⟨pullback.lift p.val q.val (p.property.trans q.property.symm), by
      change pullback.lift p.val q.val _ ≫ (pullback.snd U.hom Y.hom ≫ Y.hom) = η
      rw [← Category.assoc, pullback.lift_snd]
      exact q.property⟩
  have hf : (finiteEtaleGeometricFiber η).map f w = p :=
    Subtype.ext (pullback.lift_fst _ _ _)
  have hg : (finiteEtaleGeometricFiber η).map g w = q :=
    Subtype.ext (pullback.lift_snd _ _ _)
  let sW := M.val.map (F.map g).op s
  let t : C(W.left, Fin r → K) := E.val.app (op (Over.mk (F.map f))) sW
  have ht : t (w.val default) = v :=
    (actualAssociatedEvaluation_as_graph η U a r ρ p W f w hf sW).symm.trans
      (actualAssociatedEvaluation_natural η U a r ρ g p w q hg s)
  letI : IsAffine W.left := actualFiniteEtaleCover_affine W
  letI : NoetherianSpace W.left := actualFiniteEtaleCover_noetherian W
  obtain ⟨V, b, qV, hb, hconst⟩ :=
    finiteEtaleNativeContinuousSection_constantNeighborhood η W t w
  let fV := b ≫ f
  let gV := b ≫ g
  have hfV : (finiteEtaleGeometricFiber η).map fV qV = p := by
    change (finiteEtaleGeometricFiber η).map (b ≫ f) qV = p
    rw [Functor.map_comp_apply, hb, hf]
  have hgV : (finiteEtaleGeometricFiber η).map gV qV = q := by
    change (finiteEtaleGeometricFiber η).map (b ≫ g) qV = q
    rw [Functor.map_comp_apply, hb, hg]
  let sV := M.val.map (F.map gV).op s
  let cV := M.val.map (F.map fV).op (actualAssociatedCanonicalSection U a r ρ v)
  let T := op (Over.mk (F.map fV))
  let bOver : Over.mk (F.map fV) ⟶ Over.mk (F.map f) :=
    Over.homMk (F.map b) (F.map_comp b f).symm
  have hsV : sV = M.val.map (F.map b).op sW := by
    change M.val.map (F.map (b ≫ g)).op s =
      M.val.map (F.map b).op (M.val.map (F.map g).op s)
    rw [Functor.map_comp, op_comp, PresheafOfModules.map_comp_apply]
  have hn := CategoryTheory.congr_fun (E.val.naturality bOver.op) sW
  change E.val.app T (M.val.map (F.map b).op sW) =
    t.comp (F.map b).left.base.hom at hn
  have hsEval : E.val.app T sV = ContinuousMap.const V.left v := by
    rw [hsV, hn]
    apply ContinuousMap.ext
    intro z
    exact (hconst z).trans ht
  let fOver : Over.mk (F.map fV) ⟶ Over.mk (𝟙 (F.obj U)) :=
    Over.homMk (F.map fV) (Category.comp_id _)
  have hc := CategoryTheory.congr_fun (E.val.naturality fOver.op)
    (actualAssociatedCanonicalSection U a r ρ v)
  change E.val.app T cV =
    (E.val.app (op (Over.mk (𝟙 (F.obj U))))
      (actualAssociatedCanonicalSection U a r ρ v)).comp (F.map fV).left.base.hom at hc
  rw [actualAssociatedCanonicalSection_evaluation] at hc
  have hcEval : E.val.app T cV = ContinuousMap.const V.left v := by
    have hconst : (ContinuousMap.const (F.obj U).left v).comp (F.map fV).left.base.hom =
        ContinuousMap.const V.left v := by
      apply ContinuousMap.ext
      intro z
      rfl
    exact hc.trans hconst
  have hsc : sV = cV :=
    (associatedVectorEvaluation_bijective r (finiteEtaleAssociatedProetaleAction U a) ρ T).1
      (hsEval.trans hcEval.symm)
  let yV : (finiteEtaleGeometricFiber η).Elements := ⟨V, qV⟩
  let yY : (finiteEtaleGeometricFiber η).Elements := ⟨Y, q⟩
  let yU : (finiteEtaleGeometricFiber η).Elements := ⟨U, p⟩
  let toY : yV ⟶ yY := CategoryOfElements.homMk _ _ gV hgV
  let toU : yV ⟶ yU := CategoryOfElements.homMk _ _ fV hfV
  calc
    D.ιColimitType (op yY) s = D.ιColimitType (op yV) sV :=
      (D.ιColimitType_map toY.op s).symm
    _ = D.ιColimitType (op yV) cV := congrArg (D.ιColimitType (op yV)) hsc
    _ = D.ιColimitType (op yU) (actualAssociatedCanonicalSection U a r ρ v) :=
      D.ιColimitType_map toU.op _

/-- Geometric stalk evaluation is injective: equality of values gives a
finite-etale common refinement on which the original sections agree. -/
theorem finiteEtaleAssociatedVectorStalkEvaluation_injective
    (p : (finiteEtaleGeometricFiber η).obj U) :
    Function.Injective (finiteEtaleAssociatedVectorStalkEvaluation η U a r ρ p) := by
  let D := finiteEtalePresheafStalkDiagram η
    (finiteEtaleCoefficientSheafPresheaf (finiteEtaleAssociatedVectorCoefficientSheaf U a r ρ))
  intro x y h
  obtain ⟨j, s, rfl⟩ := D.ιColimitType_jointly_surjective x
  obtain ⟨j', t, rfl⟩ := D.ιColimitType_jointly_surjective y
  have hx := actualAssociatedStalk_section_normalForm η U a r ρ p j.unop.1 j.unop.2 s
  have hy := actualAssociatedStalk_section_normalForm η U a r ρ p j'.unop.1 j'.unop.2 t
  exact hx.trans ((congrArg (fun v => D.ιColimitType (op ⟨U, p⟩)
    (actualAssociatedCanonicalSection U a r ρ v)) h).trans hy.symm)

/-- A vector-fiber identification is produced from the original
coefficient sheaf, original torsor, and true geometric point. -/
def finiteEtaleAssociatedVectorStalkEquivalence
    (p : (finiteEtaleGeometricFiber η).obj U) :
    finiteEtaleCoefficientSheafGeometricStalk η (finiteEtaleAssociatedVectorCoefficientSheaf U a r ρ) ≃
      (Fin r → K) :=
  Equiv.ofBijective (finiteEtaleAssociatedVectorStalkEvaluation η U a r ρ p)
    ⟨finiteEtaleAssociatedVectorStalkEvaluation_injective η U a r ρ p,
      finiteEtaleAssociatedVectorStalkEvaluation_surjective η U a r ρ p⟩

/-- Under the proved coefficient stalk identification, the action is the
original torsor representation. -/
theorem finiteEtaleAssociatedVectorStalkEquivalence_nativeAction
    (p : (finiteEtaleGeometricFiber η).obj U)
    (he : Function.Bijective (fun g : G =>
      (finiteEtaleGeometricFiber η).map (a g).hom p))
    (α : FiniteEtaleFundamentalGroup η)
    (v : finiteEtaleCoefficientSheafGeometricStalk η (finiteEtaleAssociatedVectorCoefficientSheaf U a r ρ)) :
    finiteEtaleAssociatedVectorStalkEquivalence η U a r ρ p
      (finiteEtaleCoefficientSheafGeometricStalkAction η
        (finiteEtaleAssociatedVectorCoefficientSheaf U a r ρ) α v) =
      ρ (torsorFiberMonodromy (finiteEtaleGeometricFiber η) U a p he α)
        (finiteEtaleAssociatedVectorStalkEquivalence η U a r ρ p v) := by
  let D := finiteEtalePresheafStalkDiagram η
    (finiteEtaleCoefficientSheafPresheaf (finiteEtaleAssociatedVectorCoefficientSheaf U a r ρ))
  obtain ⟨j, s, rfl⟩ := D.ιColimitType_jointly_surjective v
  let W := actualAssociatedStalkPairCover U j.unop.1
  letI : IsAffine (pullback U.hom j.unop.1.hom) := actualFiniteEtaleCover_affine W
  letI : NoetherianSpace (pullback U.hom j.unop.1.hom : Scheme.{u}) := actualFiniteEtaleCover_noetherian W
  exact finiteEtaleAssociatedVectorGeometricEvaluation_nativeAction η U a r ρ p he α
    j.unop.1 j.unop.2 s

end Ladic
