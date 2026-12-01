/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeOverFrameBinaryMonicSection
import Ladic.NativeOverRefinedFrameRestriction
import Ladic.NativeIntegralTransitionCoefficient
import Ladic.NativeOverLineFrameTransition

/-! Construct a monic section from the nonnegative exponent of a
normalized rational transition. The smaller frame is a refinement of the
original infinity frame. The overlap equality is proved by the
injectivity of the map into the function field. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme} [IsIntegral X] (M : X.Modules)

theorem nativeOverFrameTransition_refinedCoefficient
    {A U B : X.Opens} (hBU : B ≤ U)
    (eA : M.over A ≅ SheafOfModules.unit (X.ringCatSheaf.over A))
    (eU : M.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U)) :
    (localLineRefinementIso M (homOfLE hBU) eU).hom.val.app
      (op (Over.mk (homOfLE (inf_le_right : A ⊓ B ≤ B))))
      (eA.inv.val.app (op (Over.mk (homOfLE (inf_le_left : A ⊓ B ≤ A))))
        (1 : Γ(X, A ⊓ B))) =
    X.presheaf.map (homOfLE (inf_le_inf_left A hBU)).op
      (nativeOverUnitEndomorphismCoefficient (A ⊓ U)
        ((localLineRefinementIso M (homOfLE inf_le_left) eA).inv ≫
          (localLineRefinementIso M (homOfLE inf_le_right) eU).hom)) := by
  let i : A ⊓ U ⟶ A := homOfLE inf_le_left
  let j : A ⊓ U ⟶ U := homOfLE inf_le_right
  let h : A ⊓ B ⟶ A ⊓ U := homOfLE (inf_le_inf_left A hBU)
  have hc := nativeOverRefinedFrameCoefficient_restrict M i j h eA eU
  have hf := nativeOverRefinedFrameCoefficient M (h ≫ i) (h ≫ j) eA eU
  exact hf.symm.trans hc

theorem nativeOverFrames_normalizedPositiveSection
    (A U G V : X.Opens) [Nonempty A] [Nonempty U] [Nonempty G]
    [Nonempty V] [Nonempty (A ⊓ U : X.Opens)]
    (eA : M.over A ≅ SheafOfModules.unit (X.ringCatSheaf.over A))
    (eU : M.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U))
    (B : X.Opens) [Nonempty B] [Nonempty (A ⊓ B : X.Opens)]
    (hBU : B ≤ U) (hBG : B ≤ G) (hBV : B ≤ V) (cover : A ⊔ B = ⊤)
    (g : Γ(X, G)) (hg : g ≠ 0) (v : Γ(X, V)) (hv : IsUnit v) (k : ℕ)
    (hn : X.germToFunctionField (A ⊓ U)
      (nativeOverUnitEndomorphismCoefficient (A ⊓ U)
        ((localLineRefinementIso M (homOfLE inf_le_left) eA).inv ≫
          (localLineRefinementIso M (homOfLE inf_le_right) eU).hom)) =
      X.germToFunctionField V v * (X.germToFunctionField G g) ^ (k : ℤ)) :
    ∃ s : Γ(M, ⊤), Mono (nativeGlobalSectionUnitMap M s) ∧
      nativeOverUnitEndomorphismCoefficient A
        ((nativeGlobalSectionUnitMap M s).over A ≫ eA.hom) = 1 ∧
      nativeOverUnitEndomorphismCoefficient B
        ((nativeGlobalSectionUnitMap M s).over B ≫
          (localLineRefinementIso M (homOfLE hBU) eU).hom) =
        X.presheaf.map (homOfLE hBV).op v *
          (X.presheaf.map (homOfLE hBG).op g) ^ k := by
  let eB := localLineRefinementIso M (homOfLE hBU) eU
  let t : Γ(X, B) := X.presheaf.map (homOfLE hBV).op v *
    (X.presheaf.map (homOfLE hBG).op g) ^ k
  have hgB : X.presheaf.map (homOfLE hBG).op g ≠ 0 := by
    intro hzero
    have he := nativeIntegralRestriction_germToFunctionField (homOfLE hBG) g
    rw [hzero, map_zero] at he
    exact hg (X.germToFunctionField_injective G (he.symm.trans (map_zero _).symm))
  have ht : t ≠ 0 := mul_ne_zero
    ((hv.map (X.presheaf.map (homOfLE hBV).op).hom).ne_zero)
    (pow_ne_zero k hgB)
  let c : Γ(X, A ⊓ B) := eB.hom.val.app
    (op (Over.mk (homOfLE (inf_le_right : A ⊓ B ≤ B))))
    (eA.inv.val.app (op (Over.mk (homOfLE (inf_le_left : A ⊓ B ≤ A))))
      (1 : Γ(X, A ⊓ B)))
  have hc : X.germToFunctionField (A ⊓ B) c =
      X.germToFunctionField V v * (X.germToFunctionField G g) ^ (k : ℤ) := by
    change X.germToFunctionField (A ⊓ B)
      ((localLineRefinementIso M (homOfLE hBU) eU).hom.val.app
        (op (Over.mk (homOfLE (inf_le_right : A ⊓ B ≤ B))))
        (eA.inv.val.app (op (Over.mk (homOfLE (inf_le_left : A ⊓ B ≤ A))))
          (1 : Γ(X, A ⊓ B)))) = _
    rw [nativeOverFrameTransition_refinedCoefficient M hBU eA eU,
      nativeIntegralRestriction_germToFunctionField]
    exact hn
  have hct : c = X.presheaf.map (homOfLE inf_le_right).op t := by
    apply X.germToFunctionField_injective (A ⊓ B)
    exact hc.trans (by
      rw [nativeIntegralRestriction_germToFunctionField, map_mul, map_pow,
        nativeIntegralRestriction_germToFunctionField,
        nativeIntegralRestriction_germToFunctionField, zpow_natCast])
  change eB.hom.val.app
    (op (Over.mk (homOfLE (inf_le_right : A ⊓ B ≤ B))))
    (eA.inv.val.app (op (Over.mk (homOfLE (inf_le_left : A ⊓ B ≤ A))))
      (1 : Γ(X, A ⊓ B))) = X.presheaf.map (homOfLE inf_le_right).op t at hct
  exact nativeOverFrames_binaryMonicSection M A B cover eA eB t ht hct

end Ladic
