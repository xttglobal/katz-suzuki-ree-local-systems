/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeOverFrameStalkZeroIdeal
import Ladic.IdealSheafSupportStalk

/-! Full same-section zero-ideal comparison on a two-open cover. The
affine coefficient one and the infinity coefficient unit*g^m are the
original over-frame coefficients of the section. The resulting equality
is of the full stalk ideals. -/
noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme.{u}} (M : X.Modules)

theorem nativeOverFrame_zeroIdeal_unit_power (I : X.IdealSheafData)
    (B : X.affineOpens)
    (e : M.over B.1 ≅ SheafOfModules.unit (X.ringCatSheaf.over B.1))
    (s : Γ(M, ⊤)) (v g : Γ(X, B.1)) (hv : IsUnit v) (m : ℕ)
    (hI : I.ideal B = Ideal.span {g})
    (hc : nativeOverUnitEndomorphismCoefficient B.1
      ((nativeGlobalSectionUnitMap M s).over B.1 ≫ e.hom) = v * g ^ m)
    (x : B.1) :
    nativeGlobalLineSectionZeroIdeal M s x.1 = idealSheafStalk (I ^ m) x.1 := by
  rw [nativeOverFrame_globalSection_zeroIdeal M B.1 e s x, hc, map_mul, map_pow,
    Ideal.span_singleton_mul_left_unit (hv.map (X.presheaf.germ B.1 x.1 x.2).hom),
    ← Ideal.span_singleton_pow, idealSheafStalk_pow,
    idealSheafStalk_eq_map_germ I B x.1 x.2, hI, Ideal.map_span, Set.image_singleton]

theorem nativeOverFrames_globalSection_zeroIdeal_power
    (I : X.IdealSheafData) (A : X.Opens) (B : X.affineOpens) (cover : A ⊔ B.1 = ⊤)
    (hA : ∀ x : A, idealSheafStalk I x.1 = ⊤)
    (eA : M.over A ≅ SheafOfModules.unit (X.ringCatSheaf.over A))
    (eB : M.over B.1 ≅ SheafOfModules.unit (X.ringCatSheaf.over B.1))
    (s : Γ(M, ⊤)) (v g : Γ(X, B.1)) (hv : IsUnit v) (m : ℕ)
    (hI : I.ideal B = Ideal.span {g})
    (cA : nativeOverUnitEndomorphismCoefficient A
      ((nativeGlobalSectionUnitMap M s).over A ≫ eA.hom) = 1)
    (cB : nativeOverUnitEndomorphismCoefficient B.1
      ((nativeGlobalSectionUnitMap M s).over B.1 ≫ eB.hom) = v * g ^ m) :
    ∀ x, nativeGlobalLineSectionZeroIdeal M s x = idealSheafStalk (I ^ m) x := by
  intro x
  have hx : x ∈ A ⊔ B.1 := cover.symm ▸ (show x ∈ (⊤ : X.Opens) from trivial)
  rcases hx with hx | hx
  · rw [nativeOverFrame_globalSection_zeroIdeal M A eA s ⟨x, hx⟩, cA, map_one,
      Ideal.span_singleton_one, idealSheafStalk_pow, hA ⟨x, hx⟩, Ideal.top_pow]
  · exact nativeOverFrame_zeroIdeal_unit_power M I B eB s v g hv m hI cB ⟨x, hx⟩

end Ladic
