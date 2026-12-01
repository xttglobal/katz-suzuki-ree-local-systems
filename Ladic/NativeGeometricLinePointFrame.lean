/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeGeometricPicardCore
import Ladic.LocalLineRefinement
import Mathlib.AlgebraicGeometry.AffineScheme

/-! A line has a unit frame on an affine neighborhood of every point.
The cover and frame are taken from its proved singleton bases and then
refined. -/
noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] nativeLineOverWeakSheafify nativeLineOverLocallyBijective
variable {X : Scheme.{u}}

theorem nativeGeometricLine_pointFrame (L : NativeGeometricLine X) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧
      Nonempty (L.val.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U)) := by
  obtain ⟨q, hq, hI⟩ := L.property
  letI : q.IsLocallyFreeData := hq
  let t := nativeRankOneModuleTrivializations X L.val q hI
  have hc : (⨆ i, t.X i) = ⊤ := (Opens.coversTop_iff (X : Type _) t.X).mp t.coversTop
  have hx : x ∈ ⨆ i, t.X i := by rw [hc]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  exact ⟨t.X i, hi, ⟨(t.trivialization i).symm⟩⟩

theorem nativeGeometricLine_affinePointFrame (L : NativeGeometricLine X) (x : X) :
    ∃ U : X.affineOpens, x ∈ U.1 ∧
      Nonempty (L.val.over U.1 ≅ SheafOfModules.unit (X.ringCatSheaf.over U.1)) := by
  obtain ⟨U, hx, ⟨e⟩⟩ := nativeGeometricLine_pointFrame L x
  obtain ⟨W, hW, hxW, hWU⟩ := exists_isAffineOpen_mem_and_subset hx
  exact ⟨⟨W, hW⟩, hxW, ⟨localLineRefinementIso L.val (homOfLE hWU) e⟩⟩

end Ladic
