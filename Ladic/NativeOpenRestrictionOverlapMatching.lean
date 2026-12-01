/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeOpenRestrictionPullbackComposition
import Ladic.NativeIsoConjugationMatching
import Ladic.NativeIsoComparisonSquare

/-! Canonical geometric overlap matching is equivalent to open
restriction matching. The comparisons are the original pullbackComp and
pullbackCongr maps, with no separately assumed transition identity. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u

theorem nativeOpenRestrictionPullbackCongr {X Y : Scheme.{u}}
    {f g : X ⟶ Y} [IsOpenImmersion f] [IsOpenImmersion g] (h : f = g) :
    (Scheme.Modules.restrictFunctorCongr h).hom ≫
        (Scheme.Modules.restrictFunctorIsoPullback g).hom =
      (Scheme.Modules.restrictFunctorIsoPullback f).hom ≫
        (Scheme.Modules.pullbackCongr h).hom := by
  subst g
  have hc : (Scheme.Modules.restrictFunctorCongr (rfl : f = f)).hom =
      𝟙 (Scheme.Modules.restrictFunctor f) := by
    apply NatTrans.ext
    funext M
    apply Scheme.Modules.hom_ext
    intro U
    rw [Scheme.Modules.restrictFunctorCongr_hom_app_app]
    change M.presheaf.map (eqToHom (rfl : f ''ᵁ U = f ''ᵁ U)).op = 𝟙 _
    rw [eqToHom_refl, CategoryTheory.op_id, M.presheaf.map_id]
  simp only [hc, Category.id_comp, Scheme.Modules.pullbackCongr,
    eqToIso_refl, Iso.refl_hom, Category.comp_id]

variable {X Y Z T : Scheme.{u}}
  (j : Y ⟶ X) (k : Z ⟶ X) (r : T ⟶ Y) (s : T ⟶ Z)
  [IsOpenImmersion j] [IsOpenImmersion k]
  [IsOpenImmersion r] [IsOpenImmersion s]
  (square : r ≫ j = s ≫ k)

def nativeOpenRestrictionOverlapIso (M : X.Modules) :
    (M.restrict j).restrict r ≅ (M.restrict k).restrict s :=
  ((Scheme.Modules.restrictFunctorComp r j).app M).symm ≪≫
    (Scheme.Modules.restrictFunctorCongr square).app M ≪≫
      (Scheme.Modules.restrictFunctorComp s k).app M

def nativeOpenPullbackOverlapIso (M : X.Modules) :
    (Scheme.Modules.pullback r).obj ((Scheme.Modules.pullback j).obj M) ≅
      (Scheme.Modules.pullback s).obj ((Scheme.Modules.pullback k).obj M) :=
  (Scheme.Modules.pullbackComp r j).app M ≪≫
    (Scheme.Modules.pullbackCongr square).app M ≪≫
      ((Scheme.Modules.pullbackComp s k).app M).symm

def nativeOpenRestrictionIteratedPullbackIso (j : Y ⟶ X) (r : T ⟶ Y)
    [IsOpenImmersion j] [IsOpenImmersion r] (M : X.Modules) :
    (M.restrict j).restrict r ≅
      (Scheme.Modules.pullback r).obj ((Scheme.Modules.pullback j).obj M) :=
  (Scheme.Modules.restrictFunctor r).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback j).app M) ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback r).app
      ((Scheme.Modules.pullback j).obj M)

theorem nativeOpenRestrictionIteratedPullbackIso_canonical
    (j : Y ⟶ X) (r : T ⟶ Y) [IsOpenImmersion j] [IsOpenImmersion r]
    (M : X.Modules) :
    (nativeOpenRestrictionIteratedPullbackIso j r M).hom =
      ((Scheme.Modules.restrictFunctorComp r j).app M).inv ≫
        ((Scheme.Modules.restrictFunctorIsoPullback (r ≫ j)).app M).hom ≫
          ((Scheme.Modules.pullbackComp r j).app M).inv := by
  have he := congrArg (fun t =>
    ((Scheme.Modules.restrictFunctorComp r j).app M).inv ≫ t.app M)
    (nativeOpenRestrictionCompositePullbackComparison_hom r j)
  change ((Scheme.Modules.restrictFunctorComp r j).app M).inv ≫
      (((Scheme.Modules.restrictFunctorComp r j).app M).hom ≫
        (nativeOpenRestrictionIteratedPullbackIso j r M).hom) = _ at he
  simpa only [NatTrans.comp_app, Iso.app_hom, Iso.app_inv,
    Iso.inv_hom_id_app_assoc] using he

theorem nativeOpenRestrictionIteratedPullbackIso_hom {M N : X.Modules}
    (j : Y ⟶ X) (r : T ⟶ Y) [IsOpenImmersion j] [IsOpenImmersion r]
    (p : (Scheme.Modules.pullback j).obj M ⟶ (Scheme.Modules.pullback j).obj N) :
    (nativeOpenRestrictionIteratedPullbackIso j r M).inv ≫
        (Scheme.Modules.restrictFunctor r).map
          (((Scheme.Modules.restrictFunctorIsoPullback j).app M).hom ≫ p ≫
            ((Scheme.Modules.restrictFunctorIsoPullback j).app N).inv) ≫
      (nativeOpenRestrictionIteratedPullbackIso j r N).hom =
        (Scheme.Modules.pullback r).map p := by
  let C := Scheme.Modules.restrictFunctorIsoPullback r
  have hn : (Scheme.Modules.restrictFunctor r).map p ≫
      (C.app ((Scheme.Modules.pullback j).obj N)).hom =
    (C.app ((Scheme.Modules.pullback j).obj M)).hom ≫
      (Scheme.Modules.pullback r).map p := C.hom.naturality p
  have he := congrArg (fun t =>
    (C.app ((Scheme.Modules.pullback j).obj M)).inv ≫ t) hn
  let D₁ := (Scheme.Modules.restrictFunctor r).mapIso
    ((Scheme.Modules.restrictFunctorIsoPullback j).app M)
  let D₂ := (Scheme.Modules.restrictFunctor r).mapIso
    ((Scheme.Modules.restrictFunctorIsoPullback j).app N)
  simp only [nativeOpenRestrictionIteratedPullbackIso, Iso.trans_hom,
    Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv,
    Functor.map_comp, Category.assoc]
  change (C.app ((Scheme.Modules.pullback j).obj M)).inv ≫ D₁.inv ≫
      D₁.hom ≫ (Scheme.Modules.restrictFunctor r).map p ≫ D₂.inv ≫
      D₂.hom ≫ (C.app ((Scheme.Modules.pullback j).obj N)).hom = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  change (C.app ((Scheme.Modules.pullback j).obj M)).inv ≫
      (Scheme.Modules.restrictFunctor r).map p ≫
      (C.app ((Scheme.Modules.pullback j).obj N)).hom = _
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using he

theorem nativeOpenRestrictionOverlapIso_canonical (M : X.Modules) :
    (nativeOpenRestrictionOverlapIso j k r s square M).hom =
      (nativeOpenRestrictionIteratedPullbackIso j r M).hom ≫
        (nativeOpenPullbackOverlapIso j k r s square M).hom ≫
          (nativeOpenRestrictionIteratedPullbackIso k s M).inv := by
  let C₁ := Scheme.Modules.restrictFunctorComp r j
  let C₂ := Scheme.Modules.restrictFunctorComp s k
  let R₁ := Scheme.Modules.restrictFunctorIsoPullback (r ≫ j)
  let R₂ := Scheme.Modules.restrictFunctorIsoPullback (s ≫ k)
  let P₁ := Scheme.Modules.pullbackComp r j
  let P₂ := Scheme.Modules.pullbackComp s k
  have hi₁ : nativeOpenRestrictionIteratedPullbackIso j r M =
      (C₁.app M).symm ≪≫ R₁.app M ≪≫ (P₁.app M).symm :=
    Iso.ext (nativeOpenRestrictionIteratedPullbackIso_canonical j r M)
  have hi₂ : nativeOpenRestrictionIteratedPullbackIso k s M =
      (C₂.app M).symm ≪≫ R₂.app M ≪≫ (P₂.app M).symm :=
    Iso.ext (nativeOpenRestrictionIteratedPullbackIso_canonical k s M)
  have hh := congrArg (fun t => t.app M)
    (nativeOpenRestrictionPullbackCongr square)
  change ((Scheme.Modules.restrictFunctorCongr square).app M).hom ≫
      (R₂.app M).hom = (R₁.app M).hom ≫
        ((Scheme.Modules.pullbackCongr square).app M).hom at hh
  rw [hi₁, hi₂]
  exact nativeIsoComparisonSquare (C₁.app M) (C₂.app M) (R₁.app M) (R₂.app M)
    (P₁.app M) (P₂.app M) ((Scheme.Modules.restrictFunctorCongr square).app M)
    ((Scheme.Modules.pullbackCongr square).app M) hh

theorem nativeOpenRestrictionOverlapMatching_iff {M N : X.Modules}
    (p : (Scheme.Modules.pullback j).obj M ⟶ (Scheme.Modules.pullback j).obj N)
    (q : (Scheme.Modules.pullback k).obj M ⟶ (Scheme.Modules.pullback k).obj N) :
    (Scheme.Modules.restrictFunctor r).map
        (((Scheme.Modules.restrictFunctorIsoPullback j).app M).hom ≫ p ≫
          ((Scheme.Modules.restrictFunctorIsoPullback j).app N).inv) ≫
        (nativeOpenRestrictionOverlapIso j k r s square N).hom =
      (nativeOpenRestrictionOverlapIso j k r s square M).hom ≫
        (Scheme.Modules.restrictFunctor s).map
          (((Scheme.Modules.restrictFunctorIsoPullback k).app M).hom ≫ q ≫
            ((Scheme.Modules.restrictFunctorIsoPullback k).app N).inv) ↔
    (Scheme.Modules.pullback r).map p ≫
        (nativeOpenPullbackOverlapIso j k r s square N).hom =
      (nativeOpenPullbackOverlapIso j k r s square M).hom ≫
        (Scheme.Modules.pullback s).map q := by
  rw [nativeOpenRestrictionOverlapIso_canonical, nativeOpenRestrictionOverlapIso_canonical]
  have hc := nativeIsoConjugationMatching_iff
    (nativeOpenRestrictionIteratedPullbackIso j r M)
    (nativeOpenRestrictionIteratedPullbackIso k s M)
    (nativeOpenRestrictionIteratedPullbackIso j r N)
    (nativeOpenRestrictionIteratedPullbackIso k s N)
    (nativeOpenPullbackOverlapIso j k r s square M)
    (nativeOpenPullbackOverlapIso j k r s square N)
    ((Scheme.Modules.restrictFunctor r).map
      (((Scheme.Modules.restrictFunctorIsoPullback j).app M).hom ≫ p ≫
        ((Scheme.Modules.restrictFunctorIsoPullback j).app N).inv))
    ((Scheme.Modules.restrictFunctor s).map
      (((Scheme.Modules.restrictFunctorIsoPullback k).app M).hom ≫ q ≫
        ((Scheme.Modules.restrictFunctorIsoPullback k).app N).inv))
  rw [nativeOpenRestrictionIteratedPullbackIso_hom,
    nativeOpenRestrictionIteratedPullbackIso_hom] at hc
  simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc] using hc

end Ladic
