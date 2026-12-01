/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeOverFrameBinarySection
import Ladic.NativeIntegralOverUnitCoefficientMono
import Ladic.NativeOverCoverMonomorphism
import Ladic.NativeOverGlobalSectionCoefficient

/-! The binary-frame gluing of a nonzero regular coefficient is a monic
global section. Its two coefficients are exactly one and the given
regular coefficient, rather than separately chosen local coordinates. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme} [IsIntegral X] (M : X.Modules)

theorem nativeOverFrames_binaryMonicSection (A B : X.Opens)
    [Nonempty A] [Nonempty B] (cover : A ⊔ B = ⊤)
    (eA : M.over A ≅ SheafOfModules.unit (X.ringCatSheaf.over A))
    (eB : M.over B ≅ SheafOfModules.unit (X.ringCatSheaf.over B))
    (t : Γ(X, B)) (ht : t ≠ 0)
    (hc : eB.hom.val.app (op (Over.mk (homOfLE (inf_le_right : A ⊓ B ≤ B))))
      (eA.inv.val.app (op (Over.mk (homOfLE (inf_le_left : A ⊓ B ≤ A))))
        (1 : Γ(X, A ⊓ B))) =
      X.presheaf.map (homOfLE (inf_le_right : A ⊓ B ≤ B)).op t) :
    ∃ s : Γ(M, ⊤), Mono (nativeGlobalSectionUnitMap M s) ∧
      nativeOverUnitEndomorphismCoefficient A
        ((nativeGlobalSectionUnitMap M s).over A ≫ eA.hom) = 1 ∧
      nativeOverUnitEndomorphismCoefficient B
        ((nativeGlobalSectionUnitMap M s).over B ≫ eB.hom) = t := by
  obtain ⟨s, hA, hB⟩ := nativeOverFrames_binarySection M A B cover eA eB t hc
  have cA : nativeOverUnitEndomorphismCoefficient A
      ((nativeGlobalSectionUnitMap M s).over A ≫ eA.hom) = 1 := by
    rw [nativeOverGlobalSectionCoefficient, hA]
    exact congrArg
      (fun f : SheafOfModules.unit (X.ringCatSheaf.over A) ⟶
        SheafOfModules.unit (X.ringCatSheaf.over A) =>
          f.val.app (op (Over.mk (𝟙 A))) (1 : Γ(X, A))) eA.inv_hom_id
  have cB : nativeOverUnitEndomorphismCoefficient B
      ((nativeGlobalSectionUnitMap M s).over B ≫ eB.hom) = t := by
    rw [nativeOverGlobalSectionCoefficient, hB]
    exact congrArg
      (fun f : SheafOfModules.unit (X.ringCatSheaf.over B) ⟶
        SheafOfModules.unit (X.ringCatSheaf.over B) =>
          f.val.app (op (Over.mk (𝟙 B))) t) eB.inv_hom_id
  have mA : Mono ((nativeGlobalSectionUnitMap M s).over A) := by
    letI : Mono ((nativeGlobalSectionUnitMap M s).over A ≫ eA.hom) :=
      nativeIntegralOverUnitCoefficient_mono A _ (cA.symm ▸ one_ne_zero)
    exact mono_of_mono_fac (show (nativeGlobalSectionUnitMap M s).over A ≫ eA.hom =
      (nativeGlobalSectionUnitMap M s).over A ≫ eA.hom from rfl)
  have mB : Mono ((nativeGlobalSectionUnitMap M s).over B) := by
    letI : Mono ((nativeGlobalSectionUnitMap M s).over B ≫ eB.hom) :=
      nativeIntegralOverUnitCoefficient_mono B _ (cB.symm ▸ ht)
    exact mono_of_mono_fac (show (nativeGlobalSectionUnitMap M s).over B ≫ eB.hom =
      (nativeGlobalSectionUnitMap M s).over B ≫ eB.hom from rfl)
  have mono : Mono (nativeGlobalSectionUnitMap M s) := by
    apply nativeModuleHom_mono_of_overCover (fun i : Bool => if i then B else A)
      (fun x => by
        have hx : x ∈ A ⊔ B := cover.symm ▸ (show x ∈ (⊤ : X.Opens) from trivial)
        rcases Opens.mem_sup.mp hx with ha | hb
        · exact ⟨false, ha⟩
        · exact ⟨true, hb⟩)
    intro i
    cases i
    · exact mA
    · exact mB
  exact ⟨s, mono, cA, cB⟩

end Ladic
