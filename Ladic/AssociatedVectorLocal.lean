/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AssociatedVectorSheaf
public import Ladic.CoefficientVectorFrame

/-! Local triviality of the associated continuous vector sheaf. The
inverse is constructed by gluing the representation-translated section on
every sheet of the proved torsor coproduct. -/

@[expose] public noncomputable section
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u w
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{u}} {K : Type u} [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K] {G : Type w} [Group G] [Finite G]
  (r : ℕ) {U V : X.ProEt} (a : G →* Aut U)
  (ρ : G →* ((Fin r → K) ≃L[K] (Fin r → K)))

theorem equivariant_vector_function_on_graph (f : V ⟶ U)
    (s : C((U ⨯ V).left, Fin r → K))
    (hs : ∀ g : G, coefficientVectorValues r (ρ g)
      (s.comp (prod.map (a g).inv (𝟙 V)).left.base.hom) = s) (g : G) :
    s.comp (localDeckGraph a f g).left.base.hom =
      coefficientVectorValues r (ρ g) (s.comp (localDeckGraph a f 1).left.base.hom) := by
  ext x i
  have he := congrArg (fun z => z.left x) (localDeckGraph_comp_action a f g g)
  change (prod.map (a g).inv (𝟙 V)).left ((localDeckGraph a f g).left x) = _ at he
  have hv := congrArg (fun z : C((U ⨯ V).left, Fin r → K) =>
    z ((localDeckGraph a f g).left x)) (hs g)
  change ρ g (s ((prod.map (a g).inv (𝟙 V)).left ((localDeckGraph a f g).left x))) = _ at hv
  change s ((localDeckGraph a f g).left x) i =
    ρ g (s ((localDeckGraph a f 1).left x)) i
  simpa only [he, inv_mul_cancel] using congrFun hv.symm i

def associatedVectorEvaluation :
    (associatedVectorSheaf r a ρ).over U ⟶ (coefficientVectorModule (X := X) (K := K) r).over U where
  val.app W := by
    let M := ((associatedVectorSheaf r a ρ).over U).val.obj W
    let N := ((coefficientVectorModule (X := X) (K := K) r).over U).val.obj W
    letI : Module (C(W.unop.left.left, K)) M := M.isModule
    letI : Module (C(W.unop.left.left, K)) N := N.isModule
    exact @ModuleCat.ofHom (C(W.unop.left.left, K)) _ M N _ M.isModule _ N.isModule {
      toFun := fun s => (associatedVectorSection r a ρ W.unop.left s).comp
        (prod.lift W.unop.hom (𝟙 W.unop.left)).left.base.hom
      map_add' := by
        intro s t
        apply ContinuousMap.ext
        intro x
        funext i
        exact congrArg (fun z : C((U ⨯ W.unop.left).left, Fin r → K) =>
          z ((prod.lift W.unop.hom (𝟙 W.unop.left)).left x) i)
          (((associatedVectorSheafι r a ρ).val.app (Opposite.op W.unop.left)).hom.map_add s t)
      map_smul' := by
        intro c s
        have he := ((associatedVectorSheafι r a ρ).val.app
          (Opposite.op W.unop.left)).hom.map_smul c s
        apply ContinuousMap.ext
        intro x
        funext i
        have hp : (prod.lift W.unop.hom (𝟙 W.unop.left)).left ≫
            (prod.snd : U ⨯ W.unop.left ⟶ W.unop.left).left = 𝟙 _ :=
          congrArg (fun f => f.left) (prod.lift_snd W.unop.hom (𝟙 W.unop.left))
        have hv := congrArg (fun z : C((U ⨯ W.unop.left).left, Fin r → K) =>
          z ((prod.lift W.unop.hom (𝟙 W.unop.left)).left x) i) he
        have hx : (prod.snd : U ⨯ W.unop.left ⟶ W.unop.left).left
            ((prod.lift W.unop.hom (𝟙 W.unop.left)).left x) = x :=
          congrArg (fun f => f x) hp
        change associatedVectorSection r a ρ W.unop.left (c • s)
            ((prod.lift W.unop.hom (𝟙 W.unop.left)).left x) i =
          c ((prod.snd : U ⨯ W.unop.left ⟶ W.unop.left).left
            ((prod.lift W.unop.hom (𝟙 W.unop.left)).left x)) *
            associatedVectorSection r a ρ W.unop.left s
              ((prod.lift W.unop.hom (𝟙 W.unop.left)).left x) i at hv
        rw [hx] at hv
        exact hv }
  val.naturality {W Z} f := by
    ext s
    apply ContinuousMap.ext
    intro x
    funext i
    have hn := (associatedVectorSheafι r a ρ).val.naturality f.unop.left.op
    have he : prod.lift Z.unop.hom (𝟙 Z.unop.left) ≫ prod.map (𝟙 U) f.unop.left =
        f.unop.left ≫ prod.lift W.unop.hom (𝟙 W.unop.left) := by
      apply prod.hom_ext
      · simp only [Category.assoc, prod.map_fst, prod.lift_fst, Category.comp_id]
        exact f.unop.w.symm
      · simp only [Category.assoc, prod.map_snd, prod.lift_snd,
          prod.lift_snd_assoc, Category.id_comp, Category.comp_id]
    have hv := congrArg (fun z : C((U ⨯ Z.unop.left).left, Fin r → K) =>
      z ((prod.lift Z.unop.hom (𝟙 Z.unop.left)).left x) i)
      (CategoryTheory.congr_fun hn s)
    have he' := congrArg (fun z => z.left x) he
    change (prod.map (𝟙 U) f.unop.left).left
        ((prod.lift Z.unop.hom (𝟙 Z.unop.left)).left x) =
      (prod.lift W.unop.hom (𝟙 W.unop.left)).left (f.unop.left.left x) at he'
    change associatedVectorSection r a ρ Z.unop.left
        ((associatedVectorSheaf r a ρ).val.map f.unop.left.op s)
        ((prod.lift Z.unop.hom (𝟙 Z.unop.left)).left x) i =
      associatedVectorSection r a ρ W.unop.left s
        ((prod.map (𝟙 U) f.unop.left).left
          ((prod.lift Z.unop.hom (𝟙 Z.unop.left)).left x)) i at hv
    rw [he'] at hv
    exact hv

variable [IsIso (proetaleDeckMap a)]

theorem associatedVectorEvaluation_bijective (W : (Over U)ᵒᵖ) :
    Function.Bijective ((associatedVectorEvaluation r a ρ).val.app W) := by
  let σ := associatedVectorAction r a ρ
  haveI : Mono (invariantSheafι σ) :=
    ⟨fun _ _ h => invariantSheaf_hom_ext σ h⟩
  have hi : Function.Injective ((associatedVectorSheafι r a ρ).val.app (Opposite.op W.unop.left)) := by
    apply (ModuleCat.mono_iff_injective _).mp
    change Mono ((SheafOfModules.evaluation (coefficientRing X K) (Opposite.op W.unop.left)).map
      (invariantSheafι σ))
    infer_instance
  constructor
  · intro s t h
    apply hi
    apply localCoefficient_ext a W.unop.hom
    intro g
    have he : (associatedVectorSection r a ρ W.unop.left s).comp
        (localDeckGraph a W.unop.hom 1).left.base.hom =
        (associatedVectorSection r a ρ W.unop.left t).comp
        (localDeckGraph a W.unop.hom 1).left.base.hom := by
      rw [localDeckGraph_one]
      exact h
    exact (equivariant_vector_function_on_graph r a ρ W.unop.hom _
      (associatedVectorSection_equivariance r a ρ _ s) g).trans
      ((congrArg (coefficientVectorValues r (ρ g)) he).trans
        (equivariant_vector_function_on_graph r a ρ W.unop.hom _
          (associatedVectorSection_equivariance r a ρ _ t) g).symm)
  · intro t
    let t' : C(W.unop.left.left, Fin r → K) := t
    let s := localAssociatedVectorFunction r a ρ W.unop.hom t
    have hs (g : G) : ((σ g).hom.val.app (Opposite.op W.unop.left)) s = s :=
      localAssociatedVectorFunction_equivariant r a ρ W.unop.hom t g
    obtain ⟨z, hz, _⟩ := invariantSection_existsUnique σ (Opposite.op W.unop.left) s hs
    refine ⟨z, ?_⟩
    change (associatedVectorSection r a ρ W.unop.left z).comp
      (prod.lift W.unop.hom (𝟙 W.unop.left)).left.base.hom = t
    change associatedVectorSection r a ρ W.unop.left z = s at hz
    rw [hz, ← localDeckGraph_one a W.unop.hom]
    ext x i
    change localAssociatedVectorFunction r a ρ W.unop.hom t
      ((localDeckGraph a W.unop.hom 1).left x) i = t' x i
    rw [localAssociatedVectorFunction_on_graph, map_one]
    rfl

def associatedVectorTrivialization :
    (associatedVectorSheaf r a ρ).over U ≅ (coefficientVectorModule (X := X) (K := K) r).over U := by
  let e := associatedVectorEvaluation r a ρ
  haveI (W : (Over U)ᵒᵖ) : IsIso (e.val.app W) :=
    (ConcreteCategory.isIso_iff_bijective (e.val.app W)).mpr
      (associatedVectorEvaluation_bijective r a ρ W)
  let t := PresheafOfModules.isoMk (fun W => asIso (e.val.app W))
    (fun _ _ f => e.val.naturality f)
  exact {
    hom := e
    inv := ⟨t.inv⟩
    hom_inv_id := SheafOfModules.Hom.ext t.hom_inv_id
    inv_hom_id := SheafOfModules.Hom.ext t.inv_hom_id }

theorem associatedVectorSheaf_isLisse
    (hU : (ProEt.topology X).CoversTop (fun _ : Unit => U)) :
    IsLisseOfRank (associatedVectorSheaf r a ρ) r := by
  refine ⟨ULift.{u + 1} Unit, fun _ => U, ?_, fun _ => ?_⟩
  · intro V
    apply (ProEt.topology X).superset_covering _ (hU V)
    rintro W f ⟨i, ⟨g⟩⟩
    exact ⟨⟨()⟩, ⟨g⟩⟩
  · exact ⟨associatedVectorTrivialization r a ρ ≪≫
      (SheafOfModules.overFunctor (coefficientRing X K) U).mapIso
        (coefficientVectorFrame (X := X) (K := K) r) ≪≫
      finiteFreeRestrictionIso (coefficientRing X K) U r⟩

end Ladic
