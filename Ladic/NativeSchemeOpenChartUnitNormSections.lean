/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.KummerSheafStructure
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.Topology.Sheaves.Functors

/-! A unit norm on an open chart acts on ambient sections by original
geometric restriction, the proved commuting chart square, the chart norm,
and the inverse of the original target open-immersion section map. -/
noncomputable section
namespace Ladic
open AlgebraicGeometry CategoryTheory Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable {A B X Y : Scheme.{u}} (f : X ⟶ Y) (p : A ⟶ B)
  (b : A ⟶ X) (i : B ⟶ Y) [IsOpenImmersion i]

def nativeSchemeUnitPushforward : TopCat.Sheaf Ab.{u} B :=
  (TopCat.Sheaf.pushforward Ab.{u} p.base).obj (ringUnitsSheaf A.sheaf)

omit [IsOpenImmersion i] in
theorem nativeSchemeOpenChart_preimage (h : b ≫ f = p ≫ i) (V : Y.Opens) :
    b ⁻¹ᵁ f ⁻¹ᵁ V = p ⁻¹ᵁ i ⁻¹ᵁ V :=
  congrArg (fun g : A ⟶ Y => g ⁻¹ᵁ V) h

def nativeSchemeOpenChartUnitNormSection (h : b ≫ f = p ≫ i)
    (N : nativeSchemeUnitPushforward p ⟶ ringUnitsSheaf B.sheaf)
    (V : Y.Opens) (hV : V ≤ i.opensRange) :
    Additive (Γ(X, f ⁻¹ᵁ V))ˣ →+ Additive (Γ(Y, V))ˣ := by
  letI : IsIso (i.app V) := i.isIso_app V hV
  let e := nativeSchemeOpenChart_preimage f p b i h V
  exact ((ringUnitsAdditiveFunctor.map (b.app (f ⁻¹ᵁ V))) ≫
    ringUnitsAdditiveFunctor.map (A.presheaf.map (eqToHom e.symm).op) ≫
    N.hom.app (op (i ⁻¹ᵁ V)) ≫
    ringUnitsAdditiveFunctor.map (inv (i.app V))).hom

end Ladic
