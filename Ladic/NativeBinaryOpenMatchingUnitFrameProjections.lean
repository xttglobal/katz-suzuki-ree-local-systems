/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeBinaryOpenModuleMatching
import Ladic.NativeSchemeOverFrameAdjointCoefficient

/-! The unit-chart frames of the original matching module recover its
original pullback projections. This is an ordinary coefficient identity
before computing a Picard degree. -/
noncomputable section
namespace Ladic
open CategoryTheory Limits AlgebraicGeometry Opposite
universe u
variable {X : Scheme.{u}} (U V : X.Opens)
  (e : Scheme.Modules.restrict (SheafOfModules.unit U.toScheme.ringCatSheaf)
      (X.homOfLE (inf_le_left : U ⊓ V ≤ U)) ≅
    Scheme.Modules.restrict (SheafOfModules.unit V.toScheme.ringCatSheaf)
      (X.homOfLE (inf_le_right : U ⊓ V ≤ V)))

 def nativeBinaryOpenMatchingUnitFrame_leftProjection
    (A : Over U)
    (m : Γ(nativeBinaryOpenModuleMatching U V
      (SheafOfModules.unit U.toScheme.ringCatSheaf)
      (SheafOfModules.unit V.toScheme.ringCatSheaf) e, A.left)) := by
  have h := nativeSchemeOverFrame_adjointCoefficient U _
        (nativeBinaryOpenModuleMatchingLeftIso U V
          (SheafOfModules.unit U.toScheme.ringCatSheaf)
          (SheafOfModules.unit V.toScheme.ringCatSheaf) e) A m
  simp only [nativeBinaryOpenModuleMatchingLeftIso, asIso_hom,
    nativeBinaryOpenModuleMatchingLeft, Equiv.apply_symm_apply] at h
  exact h

 def nativeBinaryOpenMatchingUnitFrame_rightProjection
    (A : Over V)
    (m : Γ(nativeBinaryOpenModuleMatching U V
      (SheafOfModules.unit U.toScheme.ringCatSheaf)
      (SheafOfModules.unit V.toScheme.ringCatSheaf) e, A.left)) := by
  have h := nativeSchemeOverFrame_adjointCoefficient V _
        (nativeBinaryOpenModuleMatchingRightIso U V
          (SheafOfModules.unit U.toScheme.ringCatSheaf)
          (SheafOfModules.unit V.toScheme.ringCatSheaf) e) A m
  simp only [nativeBinaryOpenModuleMatchingRightIso, asIso_hom,
    nativeBinaryOpenModuleMatchingRight, Equiv.apply_symm_apply] at h
  exact h

end Ladic
