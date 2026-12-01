/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeSchemeOverProjectionUnitEnd
import Ladic.NativeSchemeCommutingSquareStructurePushforward

/-! Chart restriction commutes with geometric projection deck-unit maps.
The original scheme chart square proves the coefficient identity via
appLE composition. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u

private theorem overProjectionChart_appLE_congr
    {C D : Scheme.{u}} {f g : C ⟶ D} (h : f=g) (U : D.Opens) (V : C.Opens)
    (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) : f.appLE U V hf=g.appLE U V hg := by
  subst g
  rfl

theorem nativeSchemeOverProjectionUnitChartSquare
    {X Y A B : Scheme.{u}}
    (p : X ⟶ Y) (q : A ⟶ B) (b : A ⟶ X) (i : B ⟶ Y)
    (h : b ≫ p=q ≫ i) (d : X ⟶ X) (e : A ⟶ A)
    (hd : d ≫ p=p) (he : e ≫ q=q) (hb : e ≫ b=b ≫ d) :
    nativeSchemeOverProjectionUnitEnd p d hd ≫
        nativeSchemeCommutingSquareUnitPushforward p q b i h =
      nativeSchemeCommutingSquareUnitPushforward p q b i h ≫
        (TopCat.Sheaf.pushforward Ab.{u} i.base).map (nativeSchemeOverProjectionUnitEnd q e he) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  change ringUnitsAdditiveFunctor.map
      (d.appLE (p ⁻¹ᵁ U.unop) (p ⁻¹ᵁ U.unop) _) ≫
      ringUnitsAdditiveFunctor.map
        (b.appLE (p ⁻¹ᵁ U.unop) (q ⁻¹ᵁ i ⁻¹ᵁ U.unop) _) =
    ringUnitsAdditiveFunctor.map
      (b.appLE (p ⁻¹ᵁ U.unop) (q ⁻¹ᵁ i ⁻¹ᵁ U.unop) _) ≫
      ringUnitsAdditiveFunctor.map
        (e.appLE (q ⁻¹ᵁ i ⁻¹ᵁ U.unop) (q ⁻¹ᵁ i ⁻¹ᵁ U.unop) _)
  rw [← Functor.map_comp, ← Functor.map_comp,
    Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  apply congrArg ringUnitsAdditiveFunctor.map
  exact overProjectionChart_appLE_congr hb.symm (p ⁻¹ᵁ U.unop)
    (q ⁻¹ᵁ i ⁻¹ᵁ U.unop) _ _

end Ladic
