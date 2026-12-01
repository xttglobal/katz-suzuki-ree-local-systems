/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.KummerSheafStructure
import Mathlib.Topology.Sheaves.Functors

/-! The structural appLE map on a mixed scheme square, from original
source pushforward to the chart pushforward. This permits chart norm
maps on ambient sections, with original structure-map naturality
retained. -/
noncomputable section
namespace Ladic
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable {X Y A B : Scheme.{u}} (p : X ⟶ Y) (q : A ⟶ B)
  (b : A ⟶ X) (i : B ⟶ Y) (h : b ≫ p = q ≫ i)

private theorem nativeMixedProjectionOpen (h : b ≫ p = q ≫ i) (V : Y.Opens) :
    q ⁻¹ᵁ i ⁻¹ᵁ V ≤ b ⁻¹ᵁ p ⁻¹ᵁ V := by
  intro a ha
  have hc := congrArg (fun f : A ⟶ Y => f a) h
  change p (b a) = i (q a) at hc
  change p (b a) ∈ V
  exact hc.symm ▸ ha

def nativeSchemeCommutingSquareStructurePushforward :
    (TopCat.Sheaf.pushforward CommRingCat.{u} p.base).obj X.sheaf ⟶
      (TopCat.Sheaf.pushforward CommRingCat.{u} i.base).obj
        ((TopCat.Sheaf.pushforward CommRingCat.{u} q.base).obj A.sheaf) where
  hom := {
    app V := b.appLE (p ⁻¹ᵁ V.unop) (q ⁻¹ᵁ i ⁻¹ᵁ V.unop)
      (nativeMixedProjectionOpen p q b i h V.unop)
    naturality {V W} f := by
      change X.presheaf.map ((Opens.map p.base).map f.unop).op ≫
          b.appLE (p ⁻¹ᵁ W.unop) (q ⁻¹ᵁ i ⁻¹ᵁ W.unop) _ =
        b.appLE (p ⁻¹ᵁ V.unop) (q ⁻¹ᵁ i ⁻¹ᵁ V.unop) _ ≫
          A.presheaf.map ((Opens.map q.base).map ((Opens.map i.base).map f.unop)).op
      rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map] }

def nativeSchemeCommutingSquareUnitPushforward :
    (TopCat.Sheaf.pushforward Ab.{u} p.base).obj (ringUnitsSheaf X.sheaf) ⟶
      (TopCat.Sheaf.pushforward Ab.{u} i.base).obj
        ((TopCat.Sheaf.pushforward Ab.{u} q.base).obj (ringUnitsSheaf A.sheaf)) :=
  ⟨Functor.whiskerRight (nativeSchemeCommutingSquareStructurePushforward p q b i h).hom
    ringUnitsAdditiveFunctor⟩

theorem nativeSchemeCommutingSquareUnitPushforward_app
    (V : Y.Opens) (z : (Γ(X, p ⁻¹ᵁ V))ˣ) :
    (nativeSchemeCommutingSquareUnitPushforward p q b i h).hom.app (op V) (Additive.ofMul z) =
      Additive.ofMul (Units.map
        (b.appLE (p ⁻¹ᵁ V) (q ⁻¹ᵁ i ⁻¹ᵁ V)
          (nativeMixedProjectionOpen p q b i h V)).hom.toMonoidHom z) := rfl

end Ladic
