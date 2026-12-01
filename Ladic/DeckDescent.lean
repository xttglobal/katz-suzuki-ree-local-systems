/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoveringModule
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Category.Grp.Adjunctions

@[expose] public section

/-! # Descent of deck-invariant coefficient sections

If U covers the base and the deck graphs cover U × U in the site, the
sheaf gluing condition identifies base coefficients with the invariant
coefficient direct image. The proof uses covering sieves. Local freeness
of associated character sheaves is a further result.
-/

open CategoryTheory Limits Opposite
universe v w w'
namespace Ladic
variable {C : Type w} [Category.{w'} C] [HasBinaryProducts C]
  {J : GrothendieckTopology C} {U : C} {G : Type*} [Group G]

/-- The graphs of the deck transformations cover the pair object. -/
def DeckGraphsCover (a : G →* Aut U) : Prop :=
  Sieve.ofArrows (fun _ : G => U) (fun g => prod.lift (𝟙 U) (a g).inv) ∈ J (U ⨯ U)

theorem snd_covering (hU : J.CoversTop (fun _ : Unit => U)) (V : C) :
    Sieve.generate (Presieve.singleton (prod.snd : U ⨯ V ⟶ V)) ∈ J V := by
  apply J.superset_covering _ (hU V)
  rintro W f ⟨i, ⟨g⟩⟩
  exact ⟨U ⨯ V, prod.lift g f, prod.snd, Presieve.singleton_self _, prod.lift_snd _ _⟩

theorem invariant_section_descends (F : Cᵒᵖ ⥤ Type v) (hF : Presieve.IsSheaf J F)
    (a : G →* Aut U) (hU : J.CoversTop (fun _ : Unit => U))
    (ha : DeckGraphsCover (J := J) a) (V : C) (s : F.obj (op (U ⨯ V)))
    (hs : ∀ g, F.map (prod.map (a g).inv (𝟙 V)).op s = s) :
    ∃! t, F.map (prod.snd : U ⨯ V ⟶ V).op t = s := by
  apply Presieve.isSheafFor_singleton.mp
    ((Presieve.isSheafFor_iff_generate _).mpr (hF _ (snd_covering hU V))) s
  intro W p q hpq
  let pair : W ⟶ U ⨯ U := prod.lift (p ≫ prod.fst) (q ≫ prod.fst)
  have hcover := J.pullback_stable pair ha
  apply (hF _ hcover).isSeparatedFor.ext
  intro T f hf
  obtain ⟨g, k, hk⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp hf
  have hk₁ : k = f ≫ p ≫ prod.fst := by
    have := hk =≫ prod.fst
    simpa only [pair, Category.assoc, prod.lift_fst, prod.lift_snd, Category.comp_id] using this.symm
  have hk₂ : k ≫ (a g).inv = f ≫ q ≫ prod.fst := by
    have := hk =≫ prod.snd
    simpa only [pair, Category.assoc, prod.lift_fst, prod.lift_snd, Category.comp_id] using this.symm
  have heq : f ≫ p ≫ prod.map (a g).inv (𝟙 V) = f ≫ q := by
    apply prod.hom_ext
    · simpa only [Category.assoc, prod.map_fst, hk₁] using hk₂
    · simp only [Category.assoc, prod.map_snd, Category.comp_id]
      exact congrArg (fun z => f ≫ z) hpq
  change F.map f.op (F.map p.op s) = F.map f.op (F.map q.op s)
  have hx := congrArg (fun z => F.map (f ≫ p).op z) (hs g)
  simpa only [← Functor.map_comp_apply, ← op_comp, Category.assoc, heq] using hx.symm

variable (R : Sheaf J RingCat.{v})

private instance ringForgetIsRightAdjoint : (forget RingCat.{v}).IsRightAdjoint :=
  inferInstanceAs ((forget₂ RingCat.{v} AddCommGrpCat.{v} ⋙ forget AddCommGrpCat.{v}).IsRightAdjoint)

omit [HasBinaryProducts C] in
private theorem ring_isSheaf : Presieve.IsSheaf J (R.obj ⋙ forget RingCat) :=
  (isSheaf_iff_isSheaf_of_type _ _).mp
    ((sheafCompose J (forget RingCat)).obj R).property

theorem coefficient_snd_injective (hU : J.CoversTop (fun _ : Unit => U)) (V : C) :
    Function.Injective (R.obj.map (prod.snd : U ⨯ V ⟶ V).op) := by
  exact Presieve.isSeparatedFor_singleton.mp
    ((Presieve.isSheafFor_iff_generate _).mpr
      (ring_isSheaf R _ (snd_covering hU V))).isSeparatedFor

variable [Finite G]

/-- The canonical coefficient map is bijective on sections over every object. -/
theorem coefficientToCoveringInvariants_bijective (a : G →* Aut U)
    (hU : J.CoversTop (fun _ : Unit => U)) (ha : DeckGraphsCover (J := J) a)
    (V : Cᵒᵖ) :
    Function.Bijective ((coefficientToCoveringInvariants R U a).val.app V) := by
  let ρ := coveringGroupAction R U a
  let i := (invariantSheafι ρ).val.app V
  haveI : Mono (invariantSheafι ρ) := by
    exact { right_cancellation := fun f g h => invariantSheaf_hom_ext ρ h }
  have hi : Function.Injective i := by
    apply (ModuleCat.mono_iff_injective i).mp
    change Mono ((SheafOfModules.evaluation R V).map (invariantSheafι ρ))
    infer_instance
  have hcomp (t : R.obj.obj V) :
      i ((coefficientToCoveringInvariants R U a).val.app V t) =
        R.obj.map (prod.snd : U ⨯ V.unop ⟶ V.unop).op t := by
    have he := coefficientToCoveringInvariants_ι R U a
    exact congrArg (fun f => f.val.app V t) he
  constructor
  · intro x y h
    apply coefficient_snd_injective R hU V.unop
    rw [← hcomp, ← hcomp, h]
  · intro s
    have hs (g : G) :
        R.obj.map (prod.map (a g).inv (𝟙 V.unop)).op (i s) = i s := by
      have he := invariantSheafι_fixed ρ g
      exact congrArg (fun f => f.val.app V s) he
    obtain ⟨t, ht, _⟩ := invariant_section_descends (R.obj ⋙ forget RingCat)
      (ring_isSheaf R) a hU ha V.unop (i s) hs
    refine ⟨t, hi ?_⟩
    exact (hcomp t).trans ht

/-- Descent identifies the base coefficient module with deck-invariant sections. -/
noncomputable def coefficientCoveringInvariantsIso (a : G →* Aut U)
    (hU : J.CoversTop (fun _ : Unit => U)) (ha : DeckGraphsCover (J := J) a) :
    SheafOfModules.unit R ≅ invariantSheaf (coveringGroupAction R U a) := by
  let f := coefficientToCoveringInvariants R U a
  haveI (V : Cᵒᵖ) : IsIso (f.val.app V) :=
    (ConcreteCategory.isIso_iff_bijective (f.val.app V)).mpr
      (coefficientToCoveringInvariants_bijective R a hU ha V)
  let e := PresheafOfModules.isoMk (fun V => asIso (f.val.app V))
    (fun _ _ g => f.val.naturality g)
  exact { hom := f
          inv := ⟨e.inv⟩
          hom_inv_id := SheafOfModules.Hom.ext e.hom_inv_id
          inv_hom_id := SheafOfModules.Hom.ext e.inv_hom_id }

end Ladic
