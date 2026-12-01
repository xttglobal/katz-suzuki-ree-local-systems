/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientSplitting
public import Ladic.InvariantSections
public import Ladic.CoveringEvaluation
public import Ladic.Restriction

@[expose] public section

/-! # Local triviality of character sheaves

For a finite torsor, its character-twisted coefficient sheaf becomes the
coefficient line after restriction to the torsor. The inverse is obtained
by gluing the character-scaled section on each sheet of the proved local
coproduct. Evaluation is bijective on every object of the slice, and the
resulting sheaf isomorphism proves local freeness of rank one.
-/

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u w
set_option backward.isDefEq.respectTransparency false
namespace Ladic
variable {X : Scheme.{u}} {U V : X.ProEt} {G : Type w} [Group G] [Finite G]
  {K : Type u} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
  (a : G →* Aut U) [IsIso (proetaleDeckMap a)] (χ : G →* Kˣ) (f : V ⟶ U)

omit [Finite G] [IsIso (proetaleDeckMap a)] in
theorem localDeckGraph_comp_action (g h : G) :
    localDeckGraph a f g ≫ prod.map (a h).inv (𝟙 V) =
      localDeckGraph a f (h⁻¹ * g) := by
  apply prod.hom_ext
  · simp only [localDeckGraph, Category.assoc, prod.map_fst, prod.lift_fst, prod.lift_fst_assoc]
    rw [map_mul, map_inv]
    rfl
  · simp only [localDeckGraph, Category.assoc, prod.map_snd, prod.lift_snd, Category.comp_id]

noncomputable def localCharacterFunction (t : C(V.left, K)) : C((U ⨯ V).left, K) :=
  localCoefficientGlue a f (fun g => ContinuousMap.const _ (χ g : K) * t)

theorem localCharacterFunction_on_graph (t : C(V.left, K)) (g : G) (x : V.left) :
    localCharacterFunction a χ f t ((localDeckGraph a f g).left x) = (χ g : K) * t x :=
  congrArg (fun s : C(V.left, K) => s x) (localCoefficientGlue_comp a f _ g)

theorem localCharacterFunction_equivariant (t : C(V.left, K)) (h : G) :
    ContinuousMap.const _ (χ h : K) * (localCharacterFunction a χ f t).comp
      (prod.map (a h).inv (𝟙 V)).left.base.hom = localCharacterFunction a χ f t := by
  apply localCoefficient_ext a f
  intro g
  ext x
  change (χ h : K) * localCharacterFunction a χ f t
    ((prod.map (a h).inv (𝟙 V)).left ((localDeckGraph a f g).left x)) =
      localCharacterFunction a χ f t ((localDeckGraph a f g).left x)
  have he := congrArg (fun z => z.left x) (localDeckGraph_comp_action a f g h)
  change (prod.map (a h).inv (𝟙 V)).left ((localDeckGraph a f g).left x) = _ at he
  rw [he, localCharacterFunction_on_graph, localCharacterFunction_on_graph]
  simp [map_mul, map_inv, ← mul_assoc]

omit [Finite G] [IsIso (proetaleDeckMap a)] in
theorem equivariant_function_on_graph (s : C((U ⨯ V).left, K))
    (hs : ∀ g : G, ContinuousMap.const _ (χ g : K) *
      s.comp (prod.map (a g).inv (𝟙 V)).left.base.hom = s)
    (g : G) :
    s.comp (localDeckGraph a f g).left.base.hom =
      ContinuousMap.const _ (χ g : K) * s.comp (localDeckGraph a f 1).left.base.hom := by
  ext x
  have he := congrArg (fun z => z.left x) (localDeckGraph_comp_action a f g g)
  change (prod.map (a g).inv (𝟙 V)).left ((localDeckGraph a f g).left x) = _ at he
  have hv := congrArg (fun z : C((U ⨯ V).left, K) => z ((localDeckGraph a f g).left x)) (hs g)
  change (χ g : K) * s ((prod.map (a g).inv (𝟙 V)).left ((localDeckGraph a f g).left x)) = _ at hv
  simpa only [he, inv_mul_cancel, ContinuousMap.mul_apply, ContinuousMap.const_apply,
    ContinuousMap.comp_apply] using hv.symm

omit [Finite G] [IsIso (proetaleDeckMap a)] in
theorem localDeckGraph_one : localDeckGraph a f 1 = prod.lift f (𝟙 V) := by
  dsimp [localDeckGraph]
  rw [map_one]
  change prod.lift (f ≫ 𝟙 U) (𝟙 V) = _
  rw [Category.comp_id]

omit [IsIso (proetaleDeckMap a)] in
theorem characterSection_equivariance_map (W : X.ProEt)
    (s : (characterSheaf a χ).val.obj (Opposite.op W)) (g : G) :
    ContinuousMap.const _ (χ g : K) * (characterSection a χ W s).comp
      (prod.map (a g).inv (𝟙 W)).left.base.hom = characterSection a χ W s := by
  ext x
  exact characterSection_equivariance a χ W s g x

noncomputable def characterEvaluation :
    (characterSheaf a χ).over U ⟶ SheafOfModules.unit ((coefficientRing X K).over U) :=
  (characterSheafι a χ).over U ≫ coveringEvaluation (coefficientRing X K) U

omit [IsIso (proetaleDeckMap a)] in
theorem characterEvaluation_apply (W : (Over U)ᵒᵖ)
    (s : ((characterSheaf a χ).over U).val.obj W) :
    (show C(W.unop.left.left, K) from (characterEvaluation a χ).val.app W s) =
      (characterSection a χ W.unop.left s).comp
        (prod.lift W.unop.hom (𝟙 W.unop.left)).left.base.hom := rfl

theorem characterEvaluation_bijective (W : (Over U)ᵒᵖ) :
    Function.Bijective ((characterEvaluation a χ).val.app W) := by
  let ρ := characterCoveringAction a χ
  haveI : Mono (invariantSheafι ρ) :=
    ⟨fun _ _ h => invariantSheaf_hom_ext ρ h⟩
  have hi : Function.Injective ((characterSheafι a χ).val.app (Opposite.op W.unop.left)) := by
    apply (ModuleCat.mono_iff_injective _).mp
    change Mono ((SheafOfModules.evaluation (coefficientRing X K) (Opposite.op W.unop.left)).map
      (invariantSheafι ρ))
    infer_instance
  constructor
  · intro s t h
    apply hi
    apply localCoefficient_ext a W.unop.hom
    intro g
    have he : (characterSection a χ W.unop.left s).comp
        (localDeckGraph a W.unop.hom 1).left.base.hom =
        (characterSection a χ W.unop.left t).comp
        (localDeckGraph a W.unop.hom 1).left.base.hom := by
      rw [localDeckGraph_one]
      exact h
    exact (equivariant_function_on_graph a χ W.unop.hom _
      (characterSection_equivariance_map a χ _ s) g).trans
      ((congrArg (fun z : C(W.unop.left.left, K) => ContinuousMap.const _ (χ g : K) * z) he).trans
        (equivariant_function_on_graph a χ W.unop.hom _
          (characterSection_equivariance_map a χ _ t) g).symm)
  · intro t
    let s := localCharacterFunction a χ W.unop.hom t
    have hs (g : G) : ((ρ g).hom.val.app (Opposite.op W.unop.left)) s = s :=
      localCharacterFunction_equivariant a χ W.unop.hom t g
    obtain ⟨z, hz, _⟩ := invariantSection_existsUnique ρ (Opposite.op W.unop.left) s hs
    refine ⟨z, ?_⟩
    change (characterSection a χ W.unop.left z).comp
      (prod.lift W.unop.hom (𝟙 W.unop.left)).left.base.hom = t
    change characterSection a χ W.unop.left z = s at hz
    rw [hz, ← localDeckGraph_one a W.unop.hom]
    ext x
    change localCharacterFunction a χ W.unop.hom t ((localDeckGraph a W.unop.hom 1).left x) = (show C(W.unop.left.left, K) from t) x
    rw [localCharacterFunction_on_graph]
    simp

noncomputable def characterTrivialization :
    (characterSheaf a χ).over U ≅ SheafOfModules.unit ((coefficientRing X K).over U) := by
  let e := characterEvaluation a χ
  haveI (W : (Over U)ᵒᵖ) : IsIso (e.val.app W) :=
    (ConcreteCategory.isIso_iff_bijective (e.val.app W)).mpr
      (characterEvaluation_bijective a χ W)
  let t := PresheafOfModules.isoMk (fun W => asIso (e.val.app W))
    (fun _ _ f => e.val.naturality f)
  exact { hom := e
          inv := ⟨t.inv⟩
          hom_inv_id := SheafOfModules.Hom.ext t.hom_inv_id
          inv_hom_id := SheafOfModules.Hom.ext t.inv_hom_id }

theorem characterSheaf_isLisse (hU : (ProEt.topology X).CoversTop (fun _ : Unit => U)) :
    IsLisseOfRank (characterSheaf a χ) 1 := by
  refine ⟨ULift.{u + 1} Unit, fun _ => U, ?_, fun _ => ?_⟩
  · intro V
    apply (ProEt.topology X).superset_covering _ (hU V)
    rintro W f ⟨i, ⟨g⟩⟩
    exact ⟨⟨()⟩, ⟨g⟩⟩
  · exact ⟨characterTrivialization a χ ≪≫ (finiteFreeOneIso _).symm⟩

end Ladic
