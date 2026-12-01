/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeSchemeOpenChartUnitNormPresheaf
import Mathlib.Topology.Sheaves.Abelian

/-! Scheme coefficient pullback commutes with the mixed chart structural
map. A proved chart norm degree identity therefore gives the same
identity on all ambient subopens of that original chart, using its
coefficient isomorphism. -/
noncomputable section
namespace Ladic
open AlgebraicGeometry CategoryTheory Opposite
open CategoryTheory.Preadditive
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable {X Y A B : Scheme.{u}}
variable (p : X ⟶ Y) (q : A ⟶ B) (b : A ⟶ X) (i : B ⟶ Y)

private theorem schemeAppLE_morphism_congr {C D : Scheme.{u}} {f g : C ⟶ D}
    (h : f = g) (U : D.Opens) (V : C.Opens)
    (e : V ≤ f ⁻¹ᵁ U) (e' : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V e = g.appLE U V e' := by
  subst g
  rfl

theorem nativeSchemeCommutingSquareUnitCoefficient
    (h : b ≫ p = q ≫ i) :
    nativeSchemeOpenChartUnitCoefficient p ≫
        nativeSchemeCommutingSquareUnitPushforward p q b i h =
      nativeSchemeOpenChartUnitCoefficient i ≫
        (TopCat.Sheaf.pushforward Ab.{u} i.base).map
          (nativeSchemeOpenChartUnitCoefficient q) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  change ringUnitsAdditiveFunctor.map (p.app V.unop) ≫
      ringUnitsAdditiveFunctor.map
        (b.appLE (p ⁻¹ᵁ V.unop) (q ⁻¹ᵁ i ⁻¹ᵁ V.unop) _) =
    ringUnitsAdditiveFunctor.map (i.app V.unop) ≫
      ringUnitsAdditiveFunctor.map (q.app (i ⁻¹ᵁ V.unop))
  rw [← Functor.map_comp, ← Scheme.Hom.comp_appLE]
  have hpre : q ⁻¹ᵁ i ⁻¹ᵁ V.unop ≤ (b ≫ p) ⁻¹ᵁ V.unop := by
    simpa only [h, Scheme.Hom.comp_preimage] using
      (le_rfl : q ⁻¹ᵁ i ⁻¹ᵁ V.unop ≤ q ⁻¹ᵁ i ⁻¹ᵁ V.unop)
  have he := schemeAppLE_morphism_congr h V.unop (q ⁻¹ᵁ i ⁻¹ᵁ V.unop) hpre
    (show q ⁻¹ᵁ i ⁻¹ᵁ V.unop ≤ (q ≫ i) ⁻¹ᵁ V.unop from le_rfl)
  rw [he, Scheme.Hom.comp_appLE, Scheme.Hom.appLE_eq_app, Functor.map_comp]

variable (N : nativeSchemeUnitPushforward q ⟶ ringUnitsSheaf B.sheaf) (d : ℕ)

theorem nativeSchemeOpenChartUnitNormForward_base
    (h : b ≫ p = q ≫ i)
    (hN : nativeSchemeOpenChartUnitCoefficient q ≫ N = d • 𝟙 (ringUnitsSheaf B.sheaf)) :
    nativeSchemeOpenChartUnitCoefficient p ≫
        nativeSchemeOpenChartUnitNormForward i p q b h N =
      d • nativeSchemeOpenChartUnitCoefficient i := by
  unfold nativeSchemeOpenChartUnitNormForward
  rw [← Category.assoc, nativeSchemeCommutingSquareUnitCoefficient, Category.assoc,
    ← Functor.map_comp, hN]
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  change (nativeSchemeOpenChartUnitCoefficient i).hom.app V ≫
      (d • 𝟙 ((ringUnitsSheaf B.sheaf).obj.obj (op (i ⁻¹ᵁ V.unop)))) =
    d • (nativeSchemeOpenChartUnitCoefficient i).hom.app V
  rw [comp_nsmul]
  exact congrArg (fun f => d • f)
    (Category.comp_id ((nativeSchemeOpenChartUnitCoefficient i).hom.app V))

variable [IsOpenImmersion i]

theorem nativeSchemeOpenChartUnitNormRestriction_base
    (h : b ≫ p = q ≫ i)
    (hN : nativeSchemeOpenChartUnitCoefficient q ≫ N = d • 𝟙 (ringUnitsSheaf B.sheaf))
    (W : Y.Opens) (hW : W ≤ i.opensRange) :
    (nativeSchemeOpenChartUnitCoefficient p).hom.app (op W) ≫
        (nativeSchemeOpenChartUnitNormRestriction i p q b h N).app (op ⟨W, hW⟩) =
      d • 𝟙 ((ringUnitsSheaf Y.sheaf).obj.obj (op W)) := by
  letI : IsIso (i.app W) := i.isIso_app W hW
  letI : IsIso ((nativeSchemeOpenChartUnitCoefficient i).hom.app (op W)) := by
    change IsIso (ringUnitsAdditiveFunctor.map (i.app W))
    infer_instance
  apply (cancel_mono ((nativeSchemeOpenChartUnitCoefficient i).hom.app (op W))).mp
  have hp := congrArg (fun η => η.app (op ⟨W, hW⟩))
    (nativeSchemeOpenChartUnitNormRestriction_projected i p q b h N)
  change (nativeSchemeOpenChartUnitNormRestriction i p q b h N).app (op ⟨W, hW⟩) ≫
      (nativeSchemeOpenChartUnitCoefficient i).hom.app (op W) =
    (nativeSchemeOpenChartUnitNormForward i p q b h N).hom.app (op W) at hp
  have hf := congrArg (fun η => η.hom.app (op W))
    (nativeSchemeOpenChartUnitNormForward_base p q b i N d h hN)
  change (nativeSchemeOpenChartUnitCoefficient p).hom.app (op W) ≫
      (nativeSchemeOpenChartUnitNormForward i p q b h N).hom.app (op W) =
    d • (nativeSchemeOpenChartUnitCoefficient i).hom.app (op W) at hf
  rw [Category.assoc, hp, hf, nsmul_comp, Category.id_comp]

end Ladic
