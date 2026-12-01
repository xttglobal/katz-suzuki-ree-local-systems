/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeOverUnitEndomorphismCoordinate
import Mathlib.AlgebraicGeometry.Properties

/-! A nonzero slice-frame coefficient on an integral scheme makes the
structure-module morphism monic. All smaller nonempty opens retain
nonzero coefficients by restriction injectivity; empty opens are handled
by their terminal section rings. -/
noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem nativeIntegralOverUnitCoefficient_mono {X : Scheme.{u}} [IsIntegral X]
    (U : X.Opens) [Nonempty U]
    (φ : SheafOfModules.unit (X.ringCatSheaf.over U) ⟶
      SheafOfModules.unit (X.ringCatSheaf.over U))
    (hr : nativeOverUnitEndomorphismCoefficient U φ ≠ 0) : Mono φ := by
  have happ (V : Over U) : Function.Injective (φ.val.app (op V)) := by
    by_cases hV : (V.left : Set X).Nonempty
    · letI : Nonempty V.left := ⟨⟨hV.choose, hV.choose_spec⟩⟩
      have hc : X.presheaf.map V.hom.op
          (nativeOverUnitEndomorphismCoefficient U φ) ≠ 0 := by
        intro hz
        apply hr
        exact (map_injective_of_isIntegral X V.hom) (hz.trans (map_zero _).symm)
      intro a b hab
      let a' : Γ(X, V.left) := a
      let b' : Γ(X, V.left) := b
      have ha := nativeOverUnitEndomorphismCoefficient_apply U φ V a'
      have hb := nativeOverUnitEndomorphismCoefficient_apply U φ V b'
      change a' = b'
      exact mul_right_cancel₀ hc (ha.symm.trans (hab.trans hb))
    · have he : V.left = ⊥ := SetLike.ext' (Set.not_nonempty_iff_eq_empty.mp hV)
      letI : Subsingleton Γ(X, V.left) :=
        CommRingCat.subsingleton_of_isTerminal (X.sheaf.isTerminalOfEqEmpty he)
      intro a b _
      change (show Γ(X, V.left) from a) = (show Γ(X, V.left) from b)
      exact Subsingleton.elim (show Γ(X, V.left) from a) (show Γ(X, V.left) from b)
  constructor
  intro M f g h
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  ext m
  apply happ V.unop
  exact congrArg (fun q : M ⟶ SheafOfModules.unit (X.ringCatSheaf.over U) =>
    q.val.app V m) h

end Ladic
