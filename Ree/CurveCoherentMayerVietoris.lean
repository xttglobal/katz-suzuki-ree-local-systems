/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ReeCurveGluing
public import Ladic.StructuralAdditiveSheaf
public import Ladic.MayerVietorisHOnePresentation
public import Mathlib.Topology.Sheaves.MayerVietoris
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-! The two-affine-open Mayer–Vietoris square of the glued cubic curve,
its structure sheaf, and the resulting derived Ext boundary. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Opposite
namespace Ladic

/-- In the scheme pushout of two open immersions, the common chart has
exactly the intersection of the images of the two charts. -/
theorem binaryGluing_overlap_range {W A B : Scheme}
    (f : W ⟶ A) (g : W ⟶ B) [IsOpenImmersion f] [IsOpenImmersion g]
    (z : ↥(pushout (C := Scheme) f g)) :
    (∃ w, (f ≫ pushout.inl f g) w = z) ↔
      (∃ a, pushout.inl f g a = z) ∧ (∃ b, pushout.inr f g b = z) := by
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨⟨f w, rfl⟩, ⟨g w, ?_⟩⟩
    exact (congrArg (fun h : W ⟶ pushout f g => h w)
      (pushout.condition (f := f) (g := g))).symm
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    obtain ⟨k, fi, fj, w, hw, hv⟩ :=
      (Scheme.IsLocallyDirected.ι_eq_ι_iff (span f g)).mp (ha.trans hb.symm)
    rcases k with (_ | (_ | _))
    · cases fi
      cases fj
      exact ⟨w, (congrArg (pushout.inl f g) hw).trans ha⟩
    · cases fj
    · cases fi

end Ladic

namespace Ree.InfinityChart
open Ladic
variable {K : Type} [Field K] [CharP K 3]
  (n : ℕ) (s : K) (hs : s ≠ 0)

local instance : IsOpenImmersion (affineInclusion n s hs) := (chartInclusions_open n s hs).1
local instance : IsOpenImmersion (infinityInclusion n s hs) := (chartInclusions_open n s hs).2

def coherentAffineOpen : (gluedCurve n s hs).Opens := (affineInclusion n s hs).opensRange
def coherentInfinityOpen : (gluedCurve n s hs).Opens := (infinityInclusion n s hs).opensRange
def coherentOverlapOpen : (gluedCurve n s hs).Opens :=
  (toAffine n s ≫ affineInclusion n s hs).opensRange

theorem coherentChartOpen_sup :
    coherentAffineOpen n s hs ⊔ coherentInfinityOpen n s hs = ⊤ := by
  ext z
  constructor
  · intro _
    trivial
  · intro _
    exact chartInclusions_cover n s hs z

theorem coherentOverlapOpen_eq_inf :
    coherentOverlapOpen n s hs = coherentAffineOpen n s hs ⊓ coherentInfinityOpen n s hs := by
  ext z
  exact binaryGluing_overlap_range (toAffine n s) (toInfinity n s hs) z

theorem coherentAffineOpen_isAffine : IsAffineOpen (coherentAffineOpen n s hs) :=
  isAffineOpen_opensRange (affineInclusion n s hs)

theorem coherentInfinityOpen_isAffine : IsAffineOpen (coherentInfinityOpen n s hs) :=
  isAffineOpen_opensRange (infinityInclusion n s hs)

/-- Its upper-left corner is the image of the Laurent overlap chart, and
its lower-right corner is the whole glued curve. -/
def coherentMayerVietorisSquare :
    (Opens.grothendieckTopology (gluedCurve n s hs)).MayerVietorisSquare :=
  Opens.mayerVietorisSquare'
    { X₁ := coherentOverlapOpen n s hs
      X₂ := coherentAffineOpen n s hs
      X₃ := coherentInfinityOpen n s hs
      X₄ := ⊤
      f₁₂ := homOfLE ((coherentOverlapOpen_eq_inf n s hs).le.trans inf_le_left)
      f₁₃ := homOfLE ((coherentOverlapOpen_eq_inf n s hs).le.trans inf_le_right)
      f₂₄ := homOfLE le_top
      f₃₄ := homOfLE le_top
      fac := Subsingleton.elim _ _ }
    (coherentChartOpen_sup n s hs).symm (coherentOverlapOpen_eq_inf n s hs)

def coherentAffineSectionsIso :
    Γ(gluedCurve n s hs, coherentAffineOpen n s hs) ≅
      CommRingCat.of (QuadraticLocalCurveAlgebra n s) :=
  (IsOpenImmersion.ΓIsoTop (affineInclusion n s hs)).symm ≪≫ Scheme.ΓSpecIso _

def coherentInfinitySectionsIso :
    Γ(gluedCurve n s hs, coherentInfinityOpen n s hs) ≅
      CommRingCat.of (CoordinateAlgebra n s) :=
  (IsOpenImmersion.ΓIsoTop (infinityInclusion n s hs)).symm ≪≫ Scheme.ΓSpecIso _

def coherentOverlapSectionsIso :
    Γ(gluedCurve n s hs, coherentOverlapOpen n s hs) ≅
      CommRingCat.of (OverlapAlgebra n s) :=
  (IsOpenImmersion.ΓIsoTop (toAffine n s ≫ affineInclusion n s hs)).symm ≪≫
    Scheme.ΓSpecIso _

/-- Ext-defined coherent H¹ on the whole Zariski site. -/
abbrev CoherentHOne := (structuralAdditiveSheaf (gluedCurve n s hs)).H'.{0} 1 ⊤

def coherentOverlapZeroEquiv :
    (structuralAdditiveSheaf (gluedCurve n s hs)).H'.{0} 0
      (coherentOverlapOpen n s hs) ≃+ OverlapAlgebra n s :=
  (sheafCohomologyRepresentableZeroEquiv _ _ _).trans
    (coherentOverlapSectionsIso n s hs).commRingCatIsoToRingEquiv.toAddEquiv

/-- The Mayer–Vietoris boundary on Laurent overlap sections. Its
construction precedes any quotient or dimension comparison. -/
def coherentOverlapBoundary : OverlapAlgebra n s →+ CoherentHOne n s hs :=
  ((coherentMayerVietorisSquare n s hs).δ
    (structuralAdditiveSheaf (gluedCurve n s hs)) 0 1 rfl).hom.comp
      (coherentOverlapZeroEquiv n s hs).symm.toAddMonoidHom

end Ree.InfinityChart
