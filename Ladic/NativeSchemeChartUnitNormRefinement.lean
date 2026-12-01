/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeSchemeOpenChartUnitNormPresheaf

/-! Refinement of a chart norm through a second chart. These are
composition identities for original scheme section maps, followed by the
original coefficient inverse on an open chart. The norm diagram is an
ordinary sheaf square, independent of ambient sections or the eventual
binary gluing. -/
noncomputable section
namespace Ladic
open AlgebraicGeometry CategoryTheory Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable {X Y A B C D : Scheme.{u}}
variable (p : X ⟶ Y) (q : A ⟶ B) (r : C ⟶ D)
  (b : A ⟶ X) (c : C ⟶ A) (i : B ⟶ Y) (k : D ⟶ B)

theorem nativeSchemeChartRefinedSquare
    (h : b ≫ p = q ≫ i) (t : c ≫ q = r ≫ k) :
    (c ≫ b) ≫ p = r ≫ (k ≫ i) := by
  rw [Category.assoc, h, ← Category.assoc, t, Category.assoc]

theorem nativeSchemeCommutingSquareUnitPushforward_comp
    (h : b ≫ p = q ≫ i) (t : c ≫ q = r ≫ k) :
    nativeSchemeCommutingSquareUnitPushforward p q b i h ≫
        (TopCat.Sheaf.pushforward Ab.{u} i.base).map
          (nativeSchemeCommutingSquareUnitPushforward q r c k t) =
      nativeSchemeCommutingSquareUnitPushforward p r (c ≫ b) (k ≫ i)
        (nativeSchemeChartRefinedSquare p q r b c i k h t) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  change ringUnitsAdditiveFunctor.map
      (b.appLE (p ⁻¹ᵁ V.unop) (q ⁻¹ᵁ i ⁻¹ᵁ V.unop) _) ≫
      ringUnitsAdditiveFunctor.map
        (c.appLE (q ⁻¹ᵁ i ⁻¹ᵁ V.unop) (r ⁻¹ᵁ k ⁻¹ᵁ i ⁻¹ᵁ V.unop) _) =
    ringUnitsAdditiveFunctor.map
      ((c ≫ b).appLE (p ⁻¹ᵁ V.unop) (r ⁻¹ᵁ (k ≫ i) ⁻¹ᵁ V.unop) _)
  rw [← Functor.map_comp, Scheme.Hom.appLE_comp_appLE]
  simp only [Scheme.Hom.comp_preimage]

theorem nativeSchemeOpenChartUnitCoefficient_comp :
    nativeSchemeOpenChartUnitCoefficient (k ≫ i) =
      nativeSchemeOpenChartUnitCoefficient i ≫
        (TopCat.Sheaf.pushforward Ab.{u} i.base).map
          (nativeSchemeOpenChartUnitCoefficient k) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  change ringUnitsAdditiveFunctor.map ((k ≫ i).app V.unop) =
    ringUnitsAdditiveFunctor.map (i.app V.unop) ≫
      ringUnitsAdditiveFunctor.map (k.app (i ⁻¹ᵁ V.unop))
  rw [Scheme.Hom.comp_app, Functor.map_comp]

variable (N : nativeSchemeUnitPushforward q ⟶ ringUnitsSheaf B.sheaf)
  (M : nativeSchemeUnitPushforward r ⟶ ringUnitsSheaf D.sheaf)

theorem nativeSchemeOpenChartUnitNormForward_refinement
    (h : b ≫ p = q ≫ i) (t : c ≫ q = r ≫ k)
    (hN : N ≫ nativeSchemeOpenChartUnitCoefficient k =
      nativeSchemeOpenChartUnitNormForward k q r c t M) :
    nativeSchemeOpenChartUnitNormForward i p q b h N ≫
        (TopCat.Sheaf.pushforward Ab.{u} i.base).map
          (nativeSchemeOpenChartUnitCoefficient k) =
      nativeSchemeOpenChartUnitNormForward (k ≫ i) p r (c ≫ b)
        (nativeSchemeChartRefinedSquare p q r b c i k h t) M := by
  unfold nativeSchemeOpenChartUnitNormForward
  rw [Category.assoc, ← Functor.map_comp, hN]
  rw [nativeSchemeOpenChartUnitNormForward, Functor.map_comp, ← Category.assoc,
    nativeSchemeCommutingSquareUnitPushforward_comp]
  congr 1

variable [IsOpenImmersion i] [IsOpenImmersion k]

theorem nativeSchemeOpenChartUnitNormRestriction_refinement
    (h : b ≫ p = q ≫ i) (t : c ≫ q = r ≫ k)
    (hN : N ≫ nativeSchemeOpenChartUnitCoefficient k =
      nativeSchemeOpenChartUnitNormForward k q r c t M)
    (W : Y.Opens) (hW : W ≤ i.opensRange) (hWK : W ≤ (k ≫ i).opensRange) :
    (nativeSchemeOpenChartUnitNormRestriction i p q b h N).app (op ⟨W, hW⟩) =
      (nativeSchemeOpenChartUnitNormRestriction (k ≫ i) p r (c ≫ b)
        (nativeSchemeChartRefinedSquare p q r b c i k h t) M).app (op ⟨W, hWK⟩) := by
  letI : IsIso ((k ≫ i).app W) := (k ≫ i).isIso_app W hWK
  letI : IsIso ((nativeSchemeOpenChartUnitCoefficient (k ≫ i)).hom.app (op W)) := by
    change IsIso (ringUnitsAdditiveFunctor.map ((k ≫ i).app W))
    infer_instance
  apply (cancel_mono ((nativeSchemeOpenChartUnitCoefficient (k ≫ i)).hom.app (op W))).mp
  have hleft := congrArg (fun η => η.app (op ⟨W, hW⟩))
    (nativeSchemeOpenChartUnitNormRestriction_projected i p q b h N)
  have hright := congrArg (fun η => η.app (op ⟨W, hWK⟩))
    (nativeSchemeOpenChartUnitNormRestriction_projected (k ≫ i) p r (c ≫ b)
      (nativeSchemeChartRefinedSquare p q r b c i k h t) M)
  change (nativeSchemeOpenChartUnitNormRestriction i p q b h N).app (op ⟨W, hW⟩) ≫
      (nativeSchemeOpenChartUnitCoefficient i).hom.app (op W) =
    (nativeSchemeOpenChartUnitNormForward i p q b h N).hom.app (op W) at hleft
  change (nativeSchemeOpenChartUnitNormRestriction (k ≫ i) p r (c ≫ b)
      (nativeSchemeChartRefinedSquare p q r b c i k h t) M).app (op ⟨W, hWK⟩) ≫
      (nativeSchemeOpenChartUnitCoefficient (k ≫ i)).hom.app (op W) =
    (nativeSchemeOpenChartUnitNormForward (k ≫ i) p r (c ≫ b)
      (nativeSchemeChartRefinedSquare p q r b c i k h t) M).hom.app (op W) at hright
  have hc := congrArg (fun η => η.hom.app (op W))
    (nativeSchemeOpenChartUnitCoefficient_comp i k)
  have hn := congrArg (fun η => η.hom.app (op W))
    (nativeSchemeOpenChartUnitNormForward_refinement p q r b c i k N M h t hN)
  change (nativeSchemeOpenChartUnitCoefficient (k ≫ i)).hom.app (op W) =
    (nativeSchemeOpenChartUnitCoefficient i).hom.app (op W) ≫
      ((TopCat.Sheaf.pushforward Ab.{u} i.base).map
        (nativeSchemeOpenChartUnitCoefficient k)).hom.app (op W) at hc
  change (nativeSchemeOpenChartUnitNormForward i p q b h N).hom.app (op W) ≫
      ((TopCat.Sheaf.pushforward Ab.{u} i.base).map
        (nativeSchemeOpenChartUnitCoefficient k)).hom.app (op W) =
    (nativeSchemeOpenChartUnitNormForward (k ≫ i) p r (c ≫ b)
      (nativeSchemeChartRefinedSquare p q r b c i k h t) M).hom.app (op W) at hn
  calc
    _ = (nativeSchemeOpenChartUnitNormRestriction i p q b h N).app (op ⟨W, hW⟩) ≫
        ((nativeSchemeOpenChartUnitCoefficient i).hom.app (op W) ≫
          ((TopCat.Sheaf.pushforward Ab.{u} i.base).map
            (nativeSchemeOpenChartUnitCoefficient k)).hom.app (op W)) :=
      congrArg (fun f =>
        (nativeSchemeOpenChartUnitNormRestriction i p q b h N).app (op ⟨W, hW⟩) ≫ f) hc
    _ = ((nativeSchemeOpenChartUnitNormRestriction i p q b h N).app (op ⟨W, hW⟩) ≫
          (nativeSchemeOpenChartUnitCoefficient i).hom.app (op W)) ≫
        ((TopCat.Sheaf.pushforward Ab.{u} i.base).map
          (nativeSchemeOpenChartUnitCoefficient k)).hom.app (op W) := (Category.assoc _ _ _).symm
    _ = (nativeSchemeOpenChartUnitNormForward i p q b h N).hom.app (op W) ≫
        ((TopCat.Sheaf.pushforward Ab.{u} i.base).map
          (nativeSchemeOpenChartUnitCoefficient k)).hom.app (op W) :=
      congrArg (fun f => f ≫ ((TopCat.Sheaf.pushforward Ab.{u} i.base).map
        (nativeSchemeOpenChartUnitCoefficient k)).hom.app (op W)) hleft
    _ = (nativeSchemeOpenChartUnitNormForward (k ≫ i) p r (c ≫ b)
          (nativeSchemeChartRefinedSquare p q r b c i k h t) M).hom.app (op W) := hn
    _ = _ := hright.symm

end Ladic
