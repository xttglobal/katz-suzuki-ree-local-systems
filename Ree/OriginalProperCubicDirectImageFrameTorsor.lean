/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalProperCubicLineBaseOpenFrames
import Ladic.NativeGeometricLineFrameClass
import Ladic.NativeContinuousTorsorDirectImage

/-! The same original proper cubic direct image of every line frame
sheaf is locally nonempty, proved by finite chart spreading on both
charts. It therefore is a torsor for the direct image of structural
units. -/
noncomputable section
namespace Ree.InfinityChart
open CategoryTheory AlgebraicGeometry Ladic Opposite TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {K : Type} [Field K] [CharP K 3]
variable (n : ℕ) (s : K) (hs : s ≠ 0)
  (L : NativeGeometricLine (properCubicScheme n s hs))

theorem originalProperCubicLine_frameBaseNeighborhood
    (y : RationalBase.base (K := K)) :
    ∃ W : (RationalBase.base (K := K)).Opens, y ∈ W ∧
      Nonempty ((moduleLineFrameSheaf (properCubicScheme n s hs).sheaf L.val).obj.obj
        (op (originalProperCubicNormProjection n s hs ⁻¹ᵁ W))) := by
  rcases RationalBase.covered y with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · obtain ⟨a, ha, ht⟩ := originalProperCubicAffineLine_baseOpenFrameSection n s hs L x
    exact ⟨RationalBase.affine ''ᵁ PrimeSpectrum.basicOpen a, ⟨x, ha, rfl⟩, ht⟩
  · obtain ⟨a, ha, ht⟩ := originalProperCubicInfinityLine_baseOpenFrameSection n s hs L x
    exact ⟨RationalBase.infinity ''ᵁ PrimeSpectrum.basicOpen a, ⟨x, ha, rfl⟩, ht⟩

theorem originalProperCubicDirectImageFrame_locallyNonempty
    (U : (RationalBase.base (K := K)).Opens) :
    sheafSectionsSieve ((TopCat.Sheaf.pushforward (Type)
      (originalProperCubicNormProjection n s hs).base).obj
        (moduleLineFrameSheaf (properCubicScheme n s hs).sheaf L.val)) U ∈
          Opens.grothendieckTopology (RationalBase.base (K := K)) U := by
  intro y hy
  obtain ⟨W, hyW, ⟨t⟩⟩ := originalProperCubicLine_frameBaseNeighborhood n s hs L y
  let V := U ⊓ W
  let F := moduleLineFrameSheaf (properCubicScheme n s hs).sheaf L.val
  refine ⟨V, homOfLE inf_le_left, ?_, ⟨hy, hyW⟩⟩
  exact ⟨F.obj.map (homOfLE
    ((originalProperCubicNormProjection n s hs).preimage_mono
      (show V ≤ W from inf_le_right))).op t⟩

def originalProperCubicDirectImageFrameTorsor :
    AbelianSheafTorsor ((TopCat.Sheaf.pushforward Ab
      (originalProperCubicNormProjection n s hs).base).obj
        (ringUnitsSheaf (properCubicScheme n s hs).sheaf)) :=
  nativeContinuousTorsorDirectImage (originalProperCubicNormProjection n s hs).base
    (ringUnitsSheaf (properCubicScheme n s hs).sheaf)
    (nativeGeometricLineFrameTorsor (properCubicScheme n s hs) L)
    (originalProperCubicDirectImageFrame_locallyNonempty n s hs L)

theorem originalProperCubicDirectImageFrameTorsor_carrier :
    (originalProperCubicDirectImageFrameTorsor n s hs L).carrier =
      (TopCat.Sheaf.pushforward (Type) (originalProperCubicNormProjection n s hs).base).obj
        (moduleLineFrameSheaf (properCubicScheme n s hs).sheaf L.val) := rfl

end Ree.InfinityChart
