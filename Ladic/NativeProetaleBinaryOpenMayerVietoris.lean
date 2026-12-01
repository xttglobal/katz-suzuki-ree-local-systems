/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeProetaleHomLiftCohomology
import Ladic.ProetaleEtaleFamily
import Mathlib.CategoryTheory.Sites.SheafCohomology.MayerVietoris

/-! Two jointly covering open subschemes give a pro-etale Mayer-Vietoris
square. Its overlap is the site product, whose underlying scheme is
already identified with the fiber product. -/
noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

instance nativeLiftedProetale_hasTypeSheafify (X : Scheme.{u}) :
    HasSheafify (nativeProetaleHomLiftTopology X) (Type (u+1)) := by
  letI : (nativeProetaleHomLiftSiteEquivalence X).symm.inverse.IsDenseSubsite
      (ProEt.topology X) (nativeProetaleHomLiftTopology X) := by
    change (nativeProetaleHomLiftSiteEquivalence X).functor.IsDenseSubsite
      (ProEt.topology X) (nativeProetaleHomLiftTopology X)
    exact nativeLiftedProetale_functorDense X
  exact (nativeProetaleHomLiftSiteEquivalence X).symm.hasSheafify
    (nativeProetaleHomLiftTopology X) (ProEt.topology X) (Type (u+1))

def nativeProetaleObjectTerminalHom {X : Scheme.{u}} (U : X.ProEt) :
    U ⟶ ProEt.mk (𝟙 X) := MorphismProperty.Over.homMk U.hom (by simp)

def nativeProetaleBinaryChartSquare (X : Scheme.{u}) (U V : X.ProEt) :
    Square X.ProEt where
  X₁ := U ⨯ V
  X₂ := U
  X₃ := V
  X₄ := ProEt.mk (𝟙 X)
  f₁₂ := prod.fst
  f₁₃ := prod.snd
  f₂₄ := nativeProetaleObjectTerminalHom U
  f₃₄ := nativeProetaleObjectTerminalHom V
  fac := (proetaleIdentityIsTerminal X).hom_ext _ _

theorem nativeProetaleBinaryChartSquare_isPullback
    (X : Scheme.{u}) (U V : X.ProEt) :
    (nativeProetaleBinaryChartSquare X U V).IsPullback := by
  have hU : (proetaleIdentityIsTerminal X).from U = nativeProetaleObjectTerminalHom U :=
    (proetaleIdentityIsTerminal X).hom_ext _ _
  have hV : (proetaleIdentityIsTerminal X).from V = nativeProetaleObjectTerminalHom V :=
    (proetaleIdentityIsTerminal X).hom_ext _ _
  change CategoryTheory.IsPullback prod.fst prod.snd
    (nativeProetaleObjectTerminalHom U) (nativeProetaleObjectTerminalHom V)
  rw [← hU, ← hV]
  exact CategoryTheory.IsPullback.of_is_product (limit.isLimit (pair U V))
    (proetaleIdentityIsTerminal X)

def nativeProetaleBinaryOpenMayerVietoris
    {X Y Z : Scheme.{u}} (j : Y ⟶ X) (k : Z ⟶ X)
    [IsOpenImmersion j] [IsOpenImmersion k]
    (hcover : ∀ x : X, x ∈ Set.range j ∨ x ∈ Set.range k) :
    (nativeProetaleHomLiftTopology X).MayerVietorisSquare := by
  let U := ProEt.mk j
  let V := ProEt.mk k
  let sq := nativeProetaleBinaryChartSquare X U V
  let e := (nativeProetaleHomLiftSiteEquivalence X).functor
  haveI : Mono sq.f₂₄ := by
    constructor
    intro W a b hab
    apply MorphismProperty.Over.Hom.ext
    apply (cancel_mono j).mp
    exact congrArg (fun f => f.left) hab
  haveI : Mono sq.f₃₄ := by
    constructor
    intro W a b hab
    apply MorphismProperty.Over.Hom.ext
    apply (cancel_mono k).mp
    exact congrArg (fun f => f.left) hab
  haveI : Mono (sq.map e).f₂₄ := inferInstanceAs (Mono (e.map sq.f₂₄))
  haveI : Mono (sq.map e).f₃₄ := inferInstanceAs (Mono (e.map sq.f₃₄))
  have hc : Sieve.ofTwoArrows sq.f₂₄ sq.f₃₄ ∈ ProEt.topology X sq.X₄ := by
    let f : (i : WalkingPair) → pairFunction U V i ⟶ sq.X₄ :=
      fun i => WalkingPair.casesOn i sq.f₂₄ sq.f₃₄
    have hEt : ∀ i : WalkingPair, Etale (f i).left := by
      intro i
      cases i <;> dsimp [f, sq, nativeProetaleBinaryChartSquare, nativeProetaleObjectTerminalHom, U, V] <;> infer_instance
    have hsurj : ∀ x : sq.X₄.left, ∃ i, x ∈ Set.range (f i).left := by
      intro x
      rcases hcover x with hx | hx
      · exact ⟨WalkingPair.left, hx⟩
      · exact ⟨WalkingPair.right, hx⟩
    exact @proetale_etale_family_cover X sq.X₄ WalkingPair (pairFunction U V) f hEt hsurj
  have hc' := (Functor.IsDenseSubsite.coverPreserving
    (ProEt.topology X) (nativeProetaleHomLiftTopology X) e).cover_preserve hc
  have hlift : Sieve.ofTwoArrows (sq.map e).f₂₄ (sq.map e).f₃₄ ∈
      nativeProetaleHomLiftTopology X (sq.map e).X₄ := by
    apply (nativeProetaleHomLiftTopology X).superset_covering _ hc'
    intro W g hg
    obtain ⟨T, a, b, ha, rfl⟩ := hg
    obtain ⟨i, c, rfl⟩ := Sieve.ofArrows.exists ha
    cases i
    · refine ⟨_, b ≫ e.map c, _, ⟨WalkingPair.left⟩, ?_⟩
      simp only [Functor.map_comp, Category.assoc]
      rfl
    · refine ⟨_, b ≫ e.map c, _, ⟨WalkingPair.right⟩, ?_⟩
      simp only [Functor.map_comp, Category.assoc]
      rfl
  exact GrothendieckTopology.MayerVietorisSquare.mk_of_isPullback
    (J := nativeProetaleHomLiftTopology X) (sq.map e) ((nativeProetaleBinaryChartSquare_isPullback X U V).map e) hlift

end Ladic
