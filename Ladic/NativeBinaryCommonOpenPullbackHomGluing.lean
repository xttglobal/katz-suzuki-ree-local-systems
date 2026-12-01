/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeOpenRestrictionSubopenRefinement
import Ladic.NativeOpenRestrictionOverlapMatching
import Ladic.NativeBinaryOpenRestrictionHomGluing

/-! The original canonical overlap square on a common open chart gives
the intersection compatibility, and hence the unique original global
morphism with prescribed geometric chart maps. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable {X Y Z T : Scheme.{u}}
  (j : Y ⟶ X) (k : Z ⟶ X) (r : T ⟶ Y) (s : T ⟶ Z)
  [IsOpenImmersion j] [IsOpenImmersion k]
  [IsOpenImmersion r] [IsOpenImmersion s]
  (square : r ≫ j = s ≫ k)
  (image : (r ≫ j).opensRange = j.opensRange ⊓ k.opensRange)
  {M N : X.Modules}

include image in
theorem nativeOpenRestrictionOverlap_compatible
    (p : M.restrict j ⟶ N.restrict j) (q : M.restrict k ⟶ N.restrict k)
    (matching : (Scheme.Modules.restrictFunctor r).map p ≫
        (nativeOpenRestrictionOverlapIso j k r s square N).hom =
      (nativeOpenRestrictionOverlapIso j k r s square M).hom ≫
        (Scheme.Modules.restrictFunctor s).map q) :
    ∀ W (hU : W ≤ j.opensRange) (hV : W ≤ k.opensRange),
      (nativeOpenRestrictionSubopenHom j p).app (op ⟨W, hU⟩) =
        (nativeOpenRestrictionSubopenHom k q).app (op ⟨W, hV⟩) := by
  let C := Scheme.Modules.restrictFunctorComp r j
  let D := Scheme.Modules.restrictFunctorComp s k
  let E := Scheme.Modules.restrictFunctorCongr square
  let pl : M.restrict (r ≫ j) ⟶ N.restrict (r ≫ j) :=
    (C.app M).hom ≫ (Scheme.Modules.restrictFunctor r).map p ≫ (C.app N).inv
  let ql : M.restrict (s ≫ k) ⟶ N.restrict (s ≫ k) :=
    (D.app M).hom ≫ (Scheme.Modules.restrictFunctor s).map q ≫ (D.app N).inv
  have hm := congrArg (fun t => (C.app M).hom ≫ t ≫ (D.app N).inv) matching
  change (C.app M).hom ≫
      ((Scheme.Modules.restrictFunctor r).map p ≫
        (C.app N).inv ≫ (E.app N).hom ≫ (D.app N).hom) ≫ (D.app N).inv =
    (C.app M).hom ≫
      ((C.app M).inv ≫ (E.app M).hom ≫ (D.app M).hom ≫
        (Scheme.Modules.restrictFunctor s).map q) ≫ (D.app N).inv at hm
  have hh : pl ≫ (E.app N).hom = (E.app M).hom ≫ ql := by
    simpa only [pl, ql, Category.assoc, Iso.hom_inv_id_assoc,
      Iso.hom_inv_id, Category.comp_id] using hm
  have he : pl = (E.app M).hom ≫ ql ≫ (E.app N).inv := by
    have hc := congrArg (fun t => t ≫ (E.app N).inv) hh
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using hc
  intro W hU hV
  have hW : W ≤ (r ≫ j).opensRange := by rw [image]; exact le_inf hU hV
  have hrange : (r ≫ j).opensRange = (s ≫ k).opensRange := by
    apply TopologicalSpace.Opens.ext
    exact congrArg (fun f : T ⟶ X => Set.range (fun t : T => f t)) square
  have hW' : W ≤ (s ≫ k).opensRange := hW.trans_eq hrange
  calc
    _ = (nativeOpenRestrictionSubopenHom (r ≫ j) pl).app (op ⟨W, hW⟩) :=
      (nativeOpenRestrictionSubopenHom_refinement j r p W hW hU).symm
    _ = (nativeOpenRestrictionSubopenHom (r ≫ j)
        ((E.app M).hom ≫ ql ≫ (E.app N).inv)).app (op ⟨W, hW⟩) :=
      congrArg (fun t => (nativeOpenRestrictionSubopenHom (r ≫ j) t).app
        (op ⟨W, hW⟩)) he
    _ = (nativeOpenRestrictionSubopenHom (s ≫ k) ql).app (op ⟨W, hW'⟩) :=
      nativeOpenRestrictionSubopenHom_equalChart square ql W hW hW'
    _ = _ := nativeOpenRestrictionSubopenHom_refinement k s q W hW' hV

include image in
theorem nativeOpenPullbackOverlap_compatible
    (p : (Scheme.Modules.pullback j).obj M ⟶ (Scheme.Modules.pullback j).obj N)
    (q : (Scheme.Modules.pullback k).obj M ⟶ (Scheme.Modules.pullback k).obj N)
    (matching : (Scheme.Modules.pullback r).map p ≫
        (nativeOpenPullbackOverlapIso j k r s square N).hom =
      (nativeOpenPullbackOverlapIso j k r s square M).hom ≫
        (Scheme.Modules.pullback s).map q) :
    ∀ W (hU : W ≤ j.opensRange) (hV : W ≤ k.opensRange),
      (nativeOpenRestrictionSubopenHom j
        (((Scheme.Modules.restrictFunctorIsoPullback j).app M).hom ≫ p ≫
          ((Scheme.Modules.restrictFunctorIsoPullback j).app N).inv)).app (op ⟨W, hU⟩) =
      (nativeOpenRestrictionSubopenHom k
        (((Scheme.Modules.restrictFunctorIsoPullback k).app M).hom ≫ q ≫
          ((Scheme.Modules.restrictFunctorIsoPullback k).app N).inv)).app (op ⟨W, hV⟩) :=
  nativeOpenRestrictionOverlap_compatible j k r s square image _ _
    ((nativeOpenRestrictionOverlapMatching_iff j k r s square p q).mpr matching)

variable (cover : j.opensRange ⊔ k.opensRange = ⊤)
  (p : (Scheme.Modules.pullback j).obj M ⟶ (Scheme.Modules.pullback j).obj N)
  (q : (Scheme.Modules.pullback k).obj M ⟶ (Scheme.Modules.pullback k).obj N)
  (matching : (Scheme.Modules.pullback r).map p ≫
      (nativeOpenPullbackOverlapIso j k r s square N).hom =
    (nativeOpenPullbackOverlapIso j k r s square M).hom ≫
      (Scheme.Modules.pullback s).map q)

include j k r s square image cover p q matching

def nativeBinaryCommonOpenPullbackHomGlue : M ⟶ N :=
  nativeBinaryOpenRestrictionHomGlue j k cover
    (((Scheme.Modules.restrictFunctorIsoPullback j).app M).hom ≫ p ≫
      ((Scheme.Modules.restrictFunctorIsoPullback j).app N).inv)
    (((Scheme.Modules.restrictFunctorIsoPullback k).app M).hom ≫ q ≫
      ((Scheme.Modules.restrictFunctorIsoPullback k).app N).inv)
    (nativeOpenPullbackOverlap_compatible j k r s square image p q matching)

theorem nativeBinaryCommonOpenPullbackHomGlue_left :
    (Scheme.Modules.pullback j).map
      (nativeBinaryCommonOpenPullbackHomGlue j k r s square image cover p q matching) = p := by
  let f := nativeBinaryCommonOpenPullbackHomGlue j k r s square image cover p q matching
  let C := Scheme.Modules.restrictFunctorIsoPullback j
  have hf : (Scheme.Modules.restrictFunctor j).map f =
      (C.app M).hom ≫ p ≫ (C.app N).inv :=
    nativeBinaryOpenRestrictionHomGlue_left j k cover _ _ _
  have hn := C.hom.naturality f
  apply (cancel_epi (C.app M).hom).mp
  calc
    _ = (Scheme.Modules.restrictFunctor j).map f ≫ (C.app N).hom := hn.symm
    _ = ((C.app M).hom ≫ p ≫ (C.app N).inv) ≫ (C.app N).hom :=
      congrArg (fun t => t ≫ (C.app N).hom) hf
    _ = _ := by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem nativeBinaryCommonOpenPullbackHomGlue_right :
    (Scheme.Modules.pullback k).map
      (nativeBinaryCommonOpenPullbackHomGlue j k r s square image cover p q matching) = q := by
  let f := nativeBinaryCommonOpenPullbackHomGlue j k r s square image cover p q matching
  let C := Scheme.Modules.restrictFunctorIsoPullback k
  have hf : (Scheme.Modules.restrictFunctor k).map f =
      (C.app M).hom ≫ q ≫ (C.app N).inv :=
    nativeBinaryOpenRestrictionHomGlue_right j k cover _ _ _
  have hn := C.hom.naturality f
  apply (cancel_epi (C.app M).hom).mp
  calc
    _ = (Scheme.Modules.restrictFunctor k).map f ≫ (C.app N).hom := hn.symm
    _ = ((C.app M).hom ≫ q ≫ (C.app N).inv) ≫ (C.app N).hom :=
      congrArg (fun t => t ≫ (C.app N).hom) hf
    _ = _ := by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem nativeBinaryCommonOpenPullbackHomGlue_unique (f : M ⟶ N)
    (hU : (Scheme.Modules.pullback j).map f = p)
    (hV : (Scheme.Modules.pullback k).map f = q) :
    f = nativeBinaryCommonOpenPullbackHomGlue j k r s square image cover p q matching := by
  apply nativeBinaryOpenRestrictionHomGlue_unique j k cover _ _ _ f
  · let C := Scheme.Modules.restrictFunctorIsoPullback j
    have hn := congrArg (fun t => t ≫ (C.app N).inv) (C.hom.naturality f)
    rw [hU] at hn
    change ((Scheme.Modules.restrictFunctor j).map f ≫ (C.app N).hom) ≫
      (C.app N).inv = ((C.app M).hom ≫ p) ≫ (C.app N).inv at hn
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using hn
  · let C := Scheme.Modules.restrictFunctorIsoPullback k
    have hn := congrArg (fun t => t ≫ (C.app N).inv) (C.hom.naturality f)
    rw [hV] at hn
    change ((Scheme.Modules.restrictFunctor k).map f ≫ (C.app N).hom) ≫
      (C.app N).inv = ((C.app M).hom ≫ q) ≫ (C.app N).inv at hn
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using hn

end Ladic
