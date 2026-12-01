/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.QuadraticCurveGluing
import Ladic.BinaryOpenGluingIntersection
import Ladic.StructuralAdditiveSheaf
import Ladic.MayerVietorisHOnePresentation
import Mathlib.Topology.Sheaves.MayerVietoris
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-! Zariski structural H¹ of the constructed Suzuki quadratic residue curve. The
two existing affine charts and their intersection supply Mathlib's Mayer–Vietoris
boundary. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Opposite
namespace Suzuki
open Ladic
variable {K : Type} [Field K] (n : ℕ)

def quadraticCoherentAffineOpen : (quadraticGluedCurve (K := K) n).Opens := (quadraticGluedAffineInclusion (K := K) n).opensRange
def quadraticCoherentInfinityOpen : (quadraticGluedCurve (K := K) n).Opens := (quadraticGluedInfinityInclusion (K := K) n).opensRange
def quadraticCoherentOverlapOpen : (quadraticGluedCurve (K := K) n).Opens :=
  (quadraticCurveOverlapToAffine (K := K) n ≫ quadraticGluedAffineInclusion (K := K) n).opensRange

theorem quadraticCoherentChartOpen_sup :
    quadraticCoherentAffineOpen (K := K) n ⊔ quadraticCoherentInfinityOpen (K := K) n = ⊤ := by
  ext z
  constructor
  · intro _
    trivial
  · intro _
    exact binaryGluing_jointly_surjective (quadraticCurveOverlapToAffine (K := K) n)
      (quadraticCurveOverlapToInfinity (K := K) n) z

theorem quadraticCoherentOverlapOpen_eq_inf :
    quadraticCoherentOverlapOpen (K := K) n = quadraticCoherentAffineOpen (K := K) n ⊓ quadraticCoherentInfinityOpen (K := K) n := by
  ext z
  exact binaryOpenGluing_overlap_range (quadraticCurveOverlapToAffine (K := K) n) (quadraticCurveOverlapToInfinity (K := K) n) z

theorem quadraticCoherentAffineOpen_isAffine : IsAffineOpen (quadraticCoherentAffineOpen (K := K) n) := by
  letI : IsAffine (quadraticASCurve (K := K) n) :=
    inferInstanceAs (IsAffine (Spec (.of (ASAlgebra (quadraticASPolynomial (K := K) n)))))
  exact isAffineOpen_opensRange (quadraticGluedAffineInclusion (K := K) n)

theorem quadraticCoherentInfinityOpen_isAffine : IsAffineOpen (quadraticCoherentInfinityOpen (K := K) n) := by
  letI : IsAffine (quadraticInfinityCurve (K := K) n) :=
    inferInstanceAs (IsAffine (Spec (.of (QuadraticInfinityAlgebra K n))))
  exact isAffineOpen_opensRange (quadraticGluedInfinityInclusion (K := K) n)

/-- Its upper-left corner is the image of the Laurent overlap chart, and
its lower-right corner is the whole glued curve. -/
def quadraticCoherentMayerVietorisSquare :
    (Opens.grothendieckTopology (quadraticGluedCurve (K := K) n)).MayerVietorisSquare :=
  Opens.mayerVietorisSquare'
    { X₁ := quadraticCoherentOverlapOpen (K := K) n
      X₂ := quadraticCoherentAffineOpen (K := K) n
      X₃ := quadraticCoherentInfinityOpen (K := K) n
      X₄ := ⊤
      f₁₂ := homOfLE ((quadraticCoherentOverlapOpen_eq_inf (K := K) n).le.trans inf_le_left)
      f₁₃ := homOfLE ((quadraticCoherentOverlapOpen_eq_inf (K := K) n).le.trans inf_le_right)
      f₂₄ := homOfLE le_top
      f₃₄ := homOfLE le_top
      fac := Subsingleton.elim _ _ }
    (quadraticCoherentChartOpen_sup (K := K) n).symm (quadraticCoherentOverlapOpen_eq_inf (K := K) n)

def quadraticCoherentAffineSectionsIso :
    Γ(quadraticGluedCurve (K := K) n, quadraticCoherentAffineOpen (K := K) n) ≅
      CommRingCat.of (ASAlgebra (quadraticASPolynomial (K := K) n)) :=
  (IsOpenImmersion.ΓIsoTop (quadraticGluedAffineInclusion (K := K) n)).symm ≪≫ Scheme.ΓSpecIso _

def quadraticCoherentInfinitySectionsIso :
    Γ(quadraticGluedCurve (K := K) n, quadraticCoherentInfinityOpen (K := K) n) ≅
      CommRingCat.of (QuadraticInfinityAlgebra K n) :=
  (IsOpenImmersion.ΓIsoTop (quadraticGluedInfinityInclusion (K := K) n)).symm ≪≫ Scheme.ΓSpecIso _

def quadraticCoherentOverlapSectionsIso :
    Γ(quadraticGluedCurve (K := K) n, quadraticCoherentOverlapOpen (K := K) n) ≅
      CommRingCat.of (QuadraticAffineOverlap K n) :=
  (IsOpenImmersion.ΓIsoTop (quadraticCurveOverlapToAffine (K := K) n ≫ quadraticGluedAffineInclusion (K := K) n)).symm ≪≫
    Scheme.ΓSpecIso _

/-- Ext-defined original coherent H¹ on the whole Zariski site. -/
abbrev QuadraticCoherentHOne := (structuralAdditiveSheaf (quadraticGluedCurve (K := K) n)).H'.{0} 1 ⊤

def quadraticCoherentOverlapZeroEquiv :
    (structuralAdditiveSheaf (quadraticGluedCurve (K := K) n)).H'.{0} 0
      (quadraticCoherentOverlapOpen (K := K) n) ≃+ QuadraticAffineOverlap K n :=
  (sheafCohomologyRepresentableZeroEquiv _ _ _).trans
    (quadraticCoherentOverlapSectionsIso (K := K) n).commRingCatIsoToRingEquiv.toAddEquiv

/-- The Mayer–Vietoris boundary on Laurent overlap sections. Its
construction precedes any quotient or dimension comparison. -/
def quadraticCoherentOverlapBoundary : QuadraticAffineOverlap K n →+ QuadraticCoherentHOne (K := K) n :=
  ((quadraticCoherentMayerVietorisSquare (K := K) n).δ
    (structuralAdditiveSheaf (quadraticGluedCurve (K := K) n)) 0 1 rfl).hom.comp
      (quadraticCoherentOverlapZeroEquiv (K := K) n).symm.toAddMonoidHom

end Suzuki
