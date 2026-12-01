/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono

/-! Compatible ideal sheaves on two open charts glue by taking the
intersection of their scheme-theoretic pushforwards. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
variable {X Y U V : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem kernel_comap_open_of_isPullback (f : X ⟶ Y) (f' : U ⟶ V)
    (iU : U ⟶ X) (iV : V ⟶ Y) [IsOpenImmersion iV] [QuasiCompact f]
    (h : IsPullback f' iU iV f) : f'.ker = f.ker.comap iV := by
  apply Scheme.IdealSheafData.ext
  funext W
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  exact Scheme.ker_ideal_of_isPullback_of_isOpenImmersion f f' iU iV h W

theorem openIdealSheaf_comap_map (I : U.IdealSheafData) (i : U ⟶ X)
    [IsOpenImmersion i] [QuasiCompact i] : (I.map i).comap i = I := by
  have h : IsPullback I.subschemeι (𝟙 _) i (I.subschemeι ≫ i) :=
    IsPullback.of_vert_isIso_mono ⟨by simp⟩
  have hk := kernel_comap_open_of_isPullback (I.subschemeι ≫ i) I.subschemeι (𝟙 _) i h
  simpa only [Scheme.IdealSheafData.map, Scheme.IdealSheafData.ker_subschemeι] using hk.symm

theorem openIdealSheaf_comap_inf (I J : X.IdealSheafData) (i : U ⟶ X)
    [IsOpenImmersion i] : (I ⊓ J).comap i = I.comap i ⊓ J.comap i := by
  apply Scheme.IdealSheafData.ext
  funext W
  simp only [Scheme.IdealSheafData.ideal_inf,
    Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Pi.inf_apply, Ideal.comap_inf]

theorem openIdealSheaf_map_comap (J : V.IdealSheafData) (i : U ⟶ X) (j : V ⟶ X)
    [IsOpenImmersion i] [QuasiCompact j] :
    (J.map j).comap i = (J.comap (pullback.snd i j)).map (pullback.fst i j) := by
  have h := (IsPullback.of_hasPullback (pullback.snd i j) J.subschemeι).paste_horiz
    (IsPullback.of_hasPullback i j)
  have hk := kernel_comap_open_of_isPullback (J.subschemeι ≫ j)
    (pullback.fst (pullback.snd i j) J.subschemeι ≫ pullback.fst i j)
    (pullback.snd (pullback.snd i j) J.subschemeι) i h
  change (J.subschemeι ≫ j).ker.comap i =
    (pullback.fst (pullback.snd i j) J.subschemeι).ker.map (pullback.fst i j)
  rw [← Scheme.Hom.ker_comp]
  exact hk.symm

def glueOpenIdealSheaves (I : U.IdealSheafData) (J : V.IdealSheafData)
    (i : U ⟶ X) (j : V ⟶ X) : X.IdealSheafData := I.map i ⊓ J.map j

theorem glueOpenIdealSheaves_left (I : U.IdealSheafData) (J : V.IdealSheafData)
    (i : U ⟶ X) (j : V ⟶ X) [IsOpenImmersion i] [QuasiCompact i] [QuasiCompact j]
    (h : J.comap (pullback.snd i j) = I.comap (pullback.fst i j)) :
    (glueOpenIdealSheaves I J i j).comap i = I := by
  unfold glueOpenIdealSheaves
  rw [openIdealSheaf_comap_inf, openIdealSheaf_comap_map, openIdealSheaf_map_comap, h]
  exact inf_eq_left.mpr (I.le_map_comap (pullback.fst i j))

theorem glueOpenIdealSheaves_right (I : U.IdealSheafData) (J : V.IdealSheafData)
    (i : U ⟶ X) (j : V ⟶ X) [IsOpenImmersion j] [QuasiCompact i] [QuasiCompact j]
    (h : I.comap (pullback.snd j i) = J.comap (pullback.fst j i)) :
    (glueOpenIdealSheaves I J i j).comap j = J := by
  unfold glueOpenIdealSheaves
  rw [inf_comm]
  exact glueOpenIdealSheaves_left J I j i h

end Ladic
