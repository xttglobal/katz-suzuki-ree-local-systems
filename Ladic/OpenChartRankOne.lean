/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SchemeRankOneIsoDescent

/-! A structural-module trivialization along an open chart yields a
trivialization on its image open. Two such charts give singleton local
bases on a covering of the original scheme. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def openChartImageUnitIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (M : Y.Modules)
    (e : (Scheme.Modules.restrictFunctor f).obj M ≅
      SheafOfModules.unit X.ringCatSheaf) :
    (Scheme.Modules.restrictFunctor (f ''ᵁ ⊤).ι).obj M ≅
      SheafOfModules.unit (f ''ᵁ ⊤).toScheme.ringCatSheaf :=
  schemeOpenImmersionImageUnitIso f M ⊤
    ((Scheme.Modules.restrictFunctor (Scheme.Opens.ι (X := X) ⊤)).mapIso e ≪≫
      Scheme.Modules.restrictUnitIso (Scheme.Opens.ι (X := X) ⊤))

def binaryOpenChartImages {X Y Z : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion g] : Bool → Z.Opens
  | false => f ''ᵁ ⊤
  | true => g ''ᵁ ⊤

theorem binaryOpenChartImages_cover {X Y Z : Scheme.{u}}
    (f : X ⟶ Z) (g : Y ⟶ Z) [IsOpenImmersion f] [IsOpenImmersion g]
    (h : ∀ z : Z, (∃ x, f x = z) ∨ (∃ y, g y = z)) :
    IsOpenCover (binaryOpenChartImages f g) := by
  change (⨆ i, binaryOpenChartImages f g i) = ⊤
  apply top_le_iff.mp
  intro z _
  rw [Opens.mem_iSup]
  rcases h z with hf | hg
  · exact ⟨false, by simpa only [binaryOpenChartImages, Scheme.Hom.image_top_eq_opensRange,
      Scheme.Hom.mem_opensRange] using hf⟩
  · exact ⟨true, by simpa only [binaryOpenChartImages, Scheme.Hom.image_top_eq_opensRange,
      Scheme.Hom.mem_opensRange] using hg⟩

end Ladic
