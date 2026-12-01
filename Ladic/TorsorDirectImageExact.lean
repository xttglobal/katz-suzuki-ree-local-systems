/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.TorsorDirectImageSheets
public import Ladic.ModuleLocalEpi
public import Mathlib.CategoryTheory.Preadditive.Biproducts

@[expose] public section
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic.FiniteCover

noncomputable def moduleFanIsLimitOfType {C : Type*} [Category* C]
    {J : GrothendieckTopology C} (R : Sheaf J RingCat.{v})
    {I : Type*} [Finite I] {M : I → SheafOfModules.{v} R} (s : Fan M)
    (h : ∀ W : Cᵒᵖ, IsLimit (Fan.mk
      ((SheafOfModules.evaluation R W ⋙ forget (ModuleCat (R.obj.obj W))).obj s.pt)
      (fun i => (SheafOfModules.evaluation R W ⋙
        forget (ModuleCat (R.obj.obj W))).map (s.proj i)))) : IsLimit s := by
  apply isLimitOfReflects (SheafOfModules.forget R)
  apply PresheafOfModules.evaluationJointlyReflectsLimits
  intro W
  apply isLimitOfReflects (forget (ModuleCat (R.obj.obj W)))
  exact (Fan.isLimitMapConeEquiv
    (SheafOfModules.evaluation R W ⋙ forget (ModuleCat (R.obj.obj W))) M s).symm (h W)

variable {X : Scheme.{u}} {U : X.ProEt} {G : Type w} [Group G] [Finite G]
  (a : G →* Aut U) [IsIso (proetaleDeckMap a)]
  (R : Sheaf (ProEt.topology X) RingCat.{u + 1})

noncomputable def torsorDirectImageFan (M : SheafOfModules.{u + 1} (R.over U)) :
    Fan (fun g : G => (SheafOfModules.overMap R (a g).hom).obj M) :=
  Fan.mk (((SheafOfModules.pushforward
    (SheafOfModules.pushforwardOver (R := R) U)).obj M).over U)
      (fun g => torsorDirectImageSheet a R g M)

noncomputable def torsorDirectImageTypeFanIsLimit
    (M : SheafOfModules.{u + 1} (R.over U)) (W : (Over U)ᵒᵖ) :
    IsLimit (Fan.mk
      ((SheafOfModules.evaluation (R.over U) W ⋙
        forget (ModuleCat ((R.over U).obj.obj W))).obj (torsorDirectImageFan a R M).pt)
      (fun g : G => (SheafOfModules.evaluation (R.over U) W ⋙
        forget (ModuleCat ((R.over U).obj.obj W))).map (torsorDirectImageSheet a R g M))) := by
  let F := M.val.presheaf ⋙ forget AddCommGrpCat.{u + 1}
  have hF : Presieve.IsSheaf ((ProEt.topology X).over U) F :=
    (isSheaf_iff_isSheaf_of_type _ _).mp
      (((sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj
        ((SheafOfModules.toSheaf _).obj M)).property)
  letI := sliceSheaf_preservesProduct U (sliceDeckCofan a W.unop)
    (sliceDeckCofanUnderlyingIsColimit a W.unop) F hF
  have hlim : IsLimit (Fan.mk (F.obj (op ((Over.star U).obj W.unop.left)))
      (fun g : G => F.map (sliceDeckGraph a W.unop g).op)) :=
    (Fan.isLimitMapConeEquiv F (fun g : G => op (sliceDeckObject a W.unop g)) _)
      (isLimitOfPreserves F (Cofan.IsColimit.op
        (sliceCofanIsColimit U (sliceDeckCofan a W.unop)
          (sliceDeckCofanUnderlyingIsColimit a W.unop))))
  exact hlim

/-- Direct image restricted to the torsor is the finite product of the
coefficient sheaf restricted along each deck automorphism. -/
noncomputable def torsorDirectImageFanIsLimit (M : SheafOfModules.{u + 1} (R.over U)) :
    IsLimit (torsorDirectImageFan a R M) :=
  moduleFanIsLimitOfType (R.over U) (torsorDirectImageFan a R M)
    (torsorDirectImageTypeFanIsLimit a R M)

noncomputable def torsorDirectImageComparison (M : SheafOfModules.{u + 1} (R.over U)) :
    ((SheafOfModules.pushforward (SheafOfModules.pushforwardOver (R := R) U)).obj M).over U ⟶
      ∏ᶜ (fun g : G => (SheafOfModules.overMap R (a g).hom).obj M) :=
  Pi.lift (fun g => torsorDirectImageSheet a R g M)

instance torsorDirectImageComparison_isIso (M : SheafOfModules.{u + 1} (R.over U)) :
    IsIso (torsorDirectImageComparison a R M) := by
  change IsIso (((torsorDirectImageFanIsLimit a R M).conePointUniqueUpToIso
    (limit.isLimit _)).hom)
  infer_instance

theorem torsorDirectImageComparison_naturality
    {M N : SheafOfModules.{u + 1} (R.over U)} (f : M ⟶ N) :
    ((SheafOfModules.pushforward (SheafOfModules.pushforwardOver (R := R) U)).map f).over U ≫
      torsorDirectImageComparison a R N =
    torsorDirectImageComparison a R M ≫
      Limits.Pi.map (fun g : G => (SheafOfModules.overMap R (a g).hom).map f) := by
  apply Pi.hom_ext
  intro g
  simp only [torsorDirectImageComparison, Category.assoc, Pi.lift_π, Pi.map_π,
    Pi.lift_π_assoc]
  exact torsorDirectImageSheet_naturality a R g f

include a in
theorem torsorDirectImage_epi_over
    {M N : SheafOfModules.{u + 1} (R.over U)} (f : M ⟶ N) [Epi f] :
    Epi (((SheafOfModules.pushforward (SheafOfModules.pushforwardOver (R := R) U)).map f).over U) := by
  classical
  letI := Fintype.ofFinite G
  letI : HasFiniteBiproducts (SheafOfModules.{u + 1} (R.over U)) :=
    HasFiniteBiproducts.of_hasFiniteProducts
  haveI (g : G) : Epi ((SheafOfModules.overMap R (a g).hom).map f) :=
    (SheafOfModules.overMap R (a g).hom).map_epi f
  haveI : Epi (Limits.Pi.map (fun g : G => (SheafOfModules.overMap R (a g).hom).map f)) :=
    Limits.Pi.map_epi _
  let p := ((SheafOfModules.pushforward (SheafOfModules.pushforwardOver (R := R) U)).map f).over U
  have h : p = torsorDirectImageComparison a R M ≫
      Limits.Pi.map (fun g : G => (SheafOfModules.overMap R (a g).hom).map f) ≫
      inv (torsorDirectImageComparison a R N) := by
    apply (cancel_mono (torsorDirectImageComparison a R N)).mp
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    exact torsorDirectImageComparison_naturality a R f
  change Epi p
  rw [h]
  infer_instance

include a in
/-- Finite torsor direct image is right exact; left exactness holds for
all direct images. The covering and torsor conditions are geometry. -/
theorem torsorDirectImage_preservesEpimorphisms
    (hU : (ProEt.topology X).CoversTop (fun _ : Unit => U)) :
    (SheafOfModules.pushforward.{u + 1}
      (SheafOfModules.pushforwardOver (R := R) U)).PreservesEpimorphisms where
  preserves {M N} f hf := by
    letI := hf
    exact module_epi_of_coversTop hU _ (fun _ => torsorDirectImage_epi_over a R f)

end Ladic.FiniteCover
