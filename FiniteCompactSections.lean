/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.CoefficientCartesianOpenBaseChange
import Ladic.CoefficientGlobalSections
import Ladic.ModuleUnderlyingSet
import Ladic.ProetaleDisjointSections
import Mathlib.AlgebraicGeometry.Limits
import FiniteCompactDerivedProducts

/-! Sections on the pro-étale site of a disjoint union, with their given
coefficient modules. The projection to each factor is restriction along
the coproduct immersion. -/
noncomputable section
universe v
namespace Katz.FiniteCompact
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Ladic Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
variable (E : Type) [Field E] [TopologicalSpace E] [IsTopologicalRing E]

def componentSectionsIso {X Y : Scheme} (j : X ⟶ Y) [IsOpenImmersion j] :
    largeCoefficientOpenRestriction E j ⋙ largeCoefficientGlobalSections E X ≅
      largeCoefficientSections E (ProEt.mk j) := by
  let J := proetaleCompose j
  let V := ProEt.mk (𝟙 X)
  let U := ProEt.mk j
  let e : J.obj V ≅ U := MorphismProperty.Over.isoMk (Iso.refl _) (by change 𝟙 X ≫ j = (𝟙 X ≫ j); rfl)
  refine Functor.isoWhiskerRight (largeCoefficientOpenRestrictionComposeIso E j) _ ≪≫ ?_ ≪≫
    largeCoefficientSectionsIso E e
  exact NatIso.ofComponents (fun _ => ModuleCat.isoMk (Iso.refl _) (by intro c; ext x; rfl))
    (by intro _ _ _; rfl)

variable {I : Type} [Fintype I] (P : I → Scheme)

def componentArrow (i : I) : ProEt.mk (Sigma.ι P i) ⟶ ProEt.mk (𝟙 (∐ P)) :=
  MorphismProperty.Over.homMk (Sigma.ι P i) (by simp)

private def familyMap {C : Type*} [Category* C] {R : Type*} [CommRing R]
    (G : C ⥤ ModuleCat.{v} R) (F : I → C ⥤ ModuleCat.{v} R) (p : ∀ i, G ⟶ F i) :
    G ⟶ family F where
  app M := ModuleCat.ofHom (X := G.obj M) (Y := ModuleCat.of R (∀ i, (F i).obj M))
    (LinearMap.pi (fun i => ((p i).app M).hom))
  naturality M N f := by
    ext x
    funext i
    exact ConcreteCategory.congr_hom ((p i).naturality f) x

def globalSectionsRestrict : largeCoefficientGlobalSections E (∐ P) ⟶
    family (fun i => largeCoefficientSections E (ProEt.mk (Sigma.ι P i))) :=
  familyMap (largeCoefficientGlobalSections E (∐ P)) _ (fun i => largeCoefficientSectionsMap E (componentArrow P i))

theorem globalSectionsRestrict_bijective (M : SheafOfModules.{1} (largeCoefficientRing (∐ P) E)) :
    Function.Bijective ((globalSectionsRestrict E P).app M) := by
  let F := (moduleUnderlyingSet (largeCoefficientRing (∐ P) E)).obj M
  let f := componentArrow P
  haveI (i : I) : IsOpenImmersion (f i).left := inferInstanceAs (IsOpenImmersion (Sigma.ι P i))
  haveI (i : I) : Mono (f i) :=
    (ProEt.forget _ ⋙ Over.forget _).mono_of_mono_map (inferInstanceAs (Mono (f i).left))
  have cover := proetale_etale_family_cover f (fun x => by
    obtain ⟨⟨i,y⟩,h⟩ := (sigmaMk P).surjective x
    exact ⟨i,y,(sigmaMk_mk P i y).symm.trans h⟩)
  have disjoint : Pairwise fun i j => Disjoint (Set.range (f i).left) (Set.range (f j).left) := by
    intro i j h
    apply Set.disjoint_iff_forall_ne.mpr
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ eq
    exact h (congrArg Sigma.fst ((sigmaι_eq_iff P i j x y).mp eq))
  have all (s : ∀ i, F.obj.obj (op (ProEt.mk (Sigma.ι P i)))) := proetaleSheaf_disjoint_glue F f cover disjoint s
  constructor
  · intro x y eq
    let s := fun i => F.obj.map (f i).op x
    exact (all s).unique (fun _ => rfl) (fun i => (congrFun eq i).symm)
  · intro s
    obtain ⟨t,ht,_⟩ := all s
    exact ⟨t,funext ht⟩

def globalSectionsDisjointIso : largeCoefficientGlobalSections E (∐ P) ≅
    family (fun i => largeCoefficientSections E (ProEt.mk (Sigma.ι P i))) := by
  let a := globalSectionsRestrict E P
  haveI : ∀ M, IsIso (a.app M) := fun M => (ConcreteCategory.isIso_iff_bijective _).mpr (globalSectionsRestrict_bijective E P M)
  letI := NatIso.isIso_of_isIso_app a
  exact asIso a

end Katz.FiniteCompact
