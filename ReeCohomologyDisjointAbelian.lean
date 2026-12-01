/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FiniteCompactSections
import Ladic.NativeProetaleOpenChartCohomologyRestriction

/-! Derived sections of an abelian pro-étale sheaf are jointly detected
on the components of any finite disjoint union. -/
noncomputable section
namespace Katz.FiniteCoefficients
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Ladic Opposite
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
variable {I : Type} [Fintype I] (P : I → Scheme)
local notation "X" => ∐ P
local notation "MSh" => Sheaf (ProEt.topology X) Ab.{1}
local notation "S" => sheafSections (ProEt.topology X) Ab.{1}
local notation "T" => (S).obj (op (ProEt.mk (𝟙 X)))
local notation "U" => fun i => ProEt.mk (Sigma.ι P i)
local notation "V" => fun i => (S).obj (op ((U) i))

def abelianRestriction (i : I) : T ⟶ V i :=
  (S).map (nativeProetaleObjectTerminalHom ((U) i)).op

def sectionCoordinates (F : MSh) : (T).obj F →+ (∀ i, (V i).obj F) :=
  AddMonoidHom.pi fun i => ((abelianRestriction P i).app F).hom

theorem sectionCoordinates_bijective (F : MSh) : Function.Bijective (sectionCoordinates P F) := by
  let Q := (sheafCompose (ProEt.topology X) (forget Ab.{1})).obj F
  let f (i : I) := nativeProetaleObjectTerminalHom ((U) i)
  haveI (i : I) : IsOpenImmersion (f i).left := inferInstanceAs (IsOpenImmersion (Sigma.ι P i))
  haveI (i : I) : Mono (f i) :=
    (ProEt.forget _ ⋙ Over.forget _).mono_of_mono_map (inferInstanceAs (Mono (f i).left))
  have cover := proetale_etale_family_cover f (fun z => by
    obtain ⟨⟨i,y⟩,h⟩ := (sigmaMk P).surjective z
    exact ⟨i,y,(sigmaMk_mk P i y).symm.trans h⟩)
  have disjoint : Pairwise fun i j => Disjoint (Set.range (f i).left) (Set.range (f j).left) := by
    intro i j h
    apply Set.disjoint_iff_forall_ne.mpr
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ eq
    exact h (congrArg Sigma.fst ((sigmaι_eq_iff P i j x y).mp eq))
  have glue (s : ∀ i, Q.obj.obj (op ((U) i))) := proetaleSheaf_disjoint_glue Q f cover disjoint s
  constructor
  · intro x y eq
    let s := fun i => Q.obj.map (f i).op x
    exact (glue s).unique (fun _ => rfl) (fun i => (congrFun eq i).symm)
  · intro s
    obtain ⟨t,ht,_⟩ := glue s
    exact ⟨t,funext ht⟩

def sectionEquiv (F : MSh) : (T).obj F ≃+ (∀ i, (V i).obj F) :=
  AddEquiv.ofBijective (sectionCoordinates P F) (sectionCoordinates_bijective P F)

noncomputable def componentExtension [DecidableEq I] (i : I) : V i ⟶ T where
  app F := AddCommGrpCat.ofHom <| (sectionEquiv P F).symm.toAddMonoidHom.comp
    (AddMonoidHom.single (fun j => ((V j).obj F : Type 1)) i)
  naturality F G a := by
    ext x
    apply (sectionEquiv P G).injective
    funext k
    symm
    change ((abelianRestriction P k).app G) (((T).map a) ((sectionEquiv P F).symm (Pi.single i x))) = _
    have h := ConcreteCategory.congr_hom ((abelianRestriction P k).naturality a) ((sectionEquiv P F).symm (Pi.single i x))
    change ((abelianRestriction P k).app G) (((T).map a) _) = (V k).map a ((abelianRestriction P k).app F _) at h
    rw [h]
    change (V k).map a ((sectionEquiv P F ((sectionEquiv P F).symm (Pi.single i x))) k) =
      ((sectionEquiv P G) ((sectionEquiv P G).symm (Pi.single i (((V i).map a) x)))) k
    rw [AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]
    by_cases hik : i = k
    · subst k; simp
    · simp only [Pi.single_eq_of_ne (Ne.symm hik)]
      exact ((V k).map a).hom.map_zero

private def evaluate {C : Type*} [Category* C] {A B : C ⥤ Ab.{1}} (F : C) (x : A.obj F) :
    (A ⟶ B) →+ B.obj F where
  toFun η := η.app F x
  map_zero' := rfl
  map_add' _ _ := rfl

theorem sumAbelianComponents [DecidableEq I] :
    ∑ i, abelianRestriction P i ≫ componentExtension P i = 𝟙 T := by
  ext F x
  change evaluate F x (∑ i, abelianRestriction P i ≫ componentExtension P i) = x
  rw [map_sum]
  apply (sectionEquiv P F).injective
  rw [map_sum]
  funext k
  change (∑ i, sectionEquiv P F ((sectionEquiv P F).symm (Pi.single i ((sectionEquiv P F x) i)))) k = _
  simp only [AddEquiv.apply_symm_apply,Finset.sum_apply]
  rw [Finset.sum_eq_single k]
  · exact Pi.single_eq_same k _
  · intro b _ h; exact Pi.single_eq_of_ne (Ne.symm h) _
  · simp

section
variable {C : Type*} [Category* C] [Abelian C] [HasInjectiveResolutions C]
private theorem derived_add {A B : C ⥤ Ab.{1}} [A.Additive] [B.Additive] (f g : A ⟶ B) (n : ℕ) :
    (f+g).rightDerived n = f.rightDerived n + g.rightDerived n := by
  ext M
  rw [NatTrans.app_add]
  let R := injectiveResolution M
  rw [R.rightDerived_app_eq (f+g) n,R.rightDerived_app_eq f n,R.rightDerived_app_eq g n]
  have h : (NatTrans.mapHomologicalComplex (f+g) _).app R.cocomplex =
      (NatTrans.mapHomologicalComplex f _).app R.cocomplex + (NatTrans.mapHomologicalComplex g _).app R.cocomplex := rfl
  rw [h,Functor.map_add,Preadditive.add_comp,Preadditive.comp_add]

private theorem derived_zero {A B : C ⥤ Ab.{1}} [A.Additive] [B.Additive] (n : ℕ) :
    (0 : A ⟶ B).rightDerived n = 0 := by
  have h := derived_add (0 : A ⟶ B) 0 n
  simpa only [zero_add, left_eq_add] using h

private theorem derived_sum {A B : C ⥤ Ab.{1}} [A.Additive] [B.Additive] (n : ℕ)
    {J : Type*} (s : Finset J) (f : J → (A ⟶ B)) :
    (∑ i ∈ s, f i).rightDerived n = ∑ i ∈ s, (f i).rightDerived n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [derived_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,derived_add,ih]

end

theorem disjointDerived_jointly (F : MSh) (n : ℕ) (x : ((T).rightDerived n).obj F)
    (hx : ∀ i, ((abelianRestriction P i).rightDerived n).app F x = 0) : x = 0 := by
  classical
  have e := congrArg (fun η : T ⟶ T => η.rightDerived n) (sumAbelianComponents P)
  rw [derived_sum,NatTrans.rightDerived_id] at e
  simp only [NatTrans.rightDerived_comp] at e
  have h := congrArg (evaluate F x) e
  rw [map_sum] at h
  change ∑ i, ((componentExtension P i).rightDerived n).app F
      (((abelianRestriction P i).rightDerived n).app F x) = x at h
  simpa only [hx,map_zero,Finset.sum_const_zero] using h.symm

end Katz.FiniteCoefficients
