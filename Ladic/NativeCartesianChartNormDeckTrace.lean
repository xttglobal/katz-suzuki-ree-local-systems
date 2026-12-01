/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeCartesianChartUnitCoefficientIso
import Ladic.NativeSchemeOverProjectionUnitChartSquare
import Ladic.NativeSchemeChartUnitNormBaseDegree

/-! A local geometric determinant deck trace yields the same trace on
every ambient subopen of a Cartesian open chart. Source/target chart
coefficients and their proved isomorphism properties supply
cancellation. Original geometric scheme squares supply deck commutation. -/
noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Preadditive AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u

theorem nativeCartesianChartNormRestriction_deckTrace
    {X Y A B : Scheme.{u}} (p : X ⟶ Y) (q : A ⟶ B) (b : A ⟶ X) (i : B ⟶ Y)
    [IsOpenImmersion b] [IsOpenImmersion i] (H : IsPullback q b i p)
    (N : nativeSchemeUnitPushforward q ⟶ ringUnitsSheaf B.sheaf)
    (d₁ d₂ : X ⟶ X) (e₁ e₂ : A ⟶ A)
    (hd₁ : d₁ ≫ p=p) (hd₂ : d₂ ≫ p=p)
    (he₁ : e₁ ≫ q=q) (he₂ : e₂ ≫ q=q)
    (hb₁ : e₁ ≫ b=b ≫ d₁) (hb₂ : e₂ ≫ b=b ≫ d₂)
    (hN : N ≫ nativeSchemeOpenChartUnitCoefficient q =
      𝟙 ((TopCat.Sheaf.pushforward Ab.{u} q.base).obj (ringUnitsSheaf A.sheaf)) +
        nativeSchemeOverProjectionUnitEnd q e₁ he₁ + nativeSchemeOverProjectionUnitEnd q e₂ he₂)
    (W : Y.Opens) (hW : W ≤ i.opensRange) :
    (nativeSchemeOpenChartUnitNormRestriction i p q b H.w.symm N).app (op ⟨W,hW⟩) ≫
        (nativeSchemeOpenChartUnitCoefficient p).hom.app (op W) =
      𝟙 (((TopCat.Sheaf.pushforward Ab.{u} p.base).obj (ringUnitsSheaf X.sheaf)).obj.obj (op W)) +
        (nativeSchemeOverProjectionUnitEnd p d₁ hd₁).hom.app (op W) +
        (nativeSchemeOverProjectionUnitEnd p d₂ hd₂).hom.app (op W) := by
  let C := nativeSchemeCommutingSquareUnitPushforward p q b i H.w.symm
  let F := (TopCat.Sheaf.pushforward Ab.{u} p.base).obj (ringUnitsSheaf X.sheaf)
  let J := nativeSchemeOpenChartUnitCoefficient i
  let P := nativeSchemeOpenChartUnitCoefficient p
  let A₀ := (nativeSchemeOpenChartUnitNormRestriction i p q b H.w.symm N).app (op ⟨W,hW⟩)
  let M := (TopCat.Sheaf.pushforward Ab.{u} i.base).map N
  let L := (TopCat.Sheaf.pushforward Ab.{u} i.base).map (nativeSchemeOpenChartUnitCoefficient q)
  let D₁ := nativeSchemeOverProjectionUnitEnd p d₁ hd₁
  let D₂ := nativeSchemeOverProjectionUnitEnd p d₂ hd₂
  let E₁ := (TopCat.Sheaf.pushforward Ab.{u} i.base).map
    (nativeSchemeOverProjectionUnitEnd q e₁ he₁)
  let E₂ := (TopCat.Sheaf.pushforward Ab.{u} i.base).map
    (nativeSchemeOverProjectionUnitEnd q e₂ he₂)
  let t := C.hom.app (op W)
  let j := J.hom.app (op W)
  let v := P.hom.app (op W)
  let m := M.hom.app (op W)
  let l := L.hom.app (op W)
  let δ₁ : F.obj.obj (op W) ⟶ F.obj.obj (op W) := D₁.hom.app (op W)
  let δ₂ : F.obj.obj (op W) ⟶ F.obj.obj (op W) := D₂.hom.app (op W)
  let ε₁ := E₁.hom.app (op W)
  let ε₂ := E₂.hom.app (op W)
  letI : IsIso t := nativeCartesianChartUnitCoefficient_isIso p q b i H W hW
  have hc : v ≫ t=j ≫ l := congrArg (fun η => η.hom.app (op W))
    (nativeSchemeCommutingSquareUnitCoefficient p q b i H.w.symm)
  have hp : A₀ ≫ j=t ≫ m := congrArg (fun η => η.app (op ⟨W,hW⟩))
    (nativeSchemeOpenChartUnitNormRestriction_projected i p q b H.w.symm N)
  have hn : m ≫ l=𝟙 _ + ε₁ + ε₂ := by
    have h := congrArg (fun η => ((TopCat.Sheaf.pushforward Ab.{u} i.base).map η).hom.app (op W)) hN
    exact h
  have hδ₁ : δ₁ ≫ t=t ≫ ε₁ := congrArg (fun η => η.hom.app (op W))
    (nativeSchemeOverProjectionUnitChartSquare p q b i H.w.symm d₁ e₁ hd₁ he₁ hb₁)
  have hδ₂ : δ₂ ≫ t=t ≫ ε₂ := congrArg (fun η => η.hom.app (op W))
    (nativeSchemeOverProjectionUnitChartSquare p q b i H.w.symm d₂ e₂ hd₂ he₂ hb₂)
  change A₀ ≫ v=𝟙 (F.obj.obj (op W)) + δ₁ + δ₂
  apply (cancel_mono t).mp
  calc
    (A₀ ≫ v) ≫ t = A₀ ≫ (v ≫ t) := Category.assoc _ _ _
    _ = A₀ ≫ (j ≫ l) := congrArg (fun z => A₀ ≫ z) hc
    _ = (A₀ ≫ j) ≫ l := (Category.assoc _ _ _).symm
    _ = (t ≫ m) ≫ l := congrArg (fun z => z ≫ l) hp
    _ = t ≫ (m ≫ l) := Category.assoc _ _ _
    _ = t ≫ (𝟙 _ + ε₁ + ε₂) := congrArg (fun z => t ≫ z) hn
    _ = (𝟙 (F.obj.obj (op W)) + δ₁ + δ₂) ≫ t := by
      rw [comp_add, comp_add, add_comp, add_comp, Category.comp_id,
        Category.id_comp, hδ₁, hδ₂]

end Ladic
