/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.FullDifferentCartier
public import Ladic.ClosedPointResidueDegree

/-! Every nongeneric point on the original full Ree source is a closed
point with canonical structural residue degree one. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

private theorem dedekindChart_point_isClosed {B : Type} [CommRing B] [IsDedekindDomain B]
    {X : Scheme} [IsIntegral X] [JacobsonSpace X]
    (i : Spec (.of B) ⟶ X) [IsOpenImmersion i] (P : PrimeSpectrum B)
    (hx : i P ≠ genericPoint X) : IsClosed ({i P} : Set X) := by
  have hP := Ladic.openChart_nonGeneric_prime_ne_bot i P hx
  have hp : IsClosed ({P} : Set (Spec (.of B))) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal P).mpr (P.isPrime.isMaximal hP)
  apply isClosed_singleton_of_isLocallyClosed_singleton
  simpa only [Set.image_singleton] using hp.isLocallyClosed.image
    i.isOpenEmbedding.isInducing i.isOpenEmbedding.isOpen_range.isLocallyClosed

theorem reeFullSource_nongeneric_isClosed (n : ℕ) (x : gluedScheme n)
    (hx : x ≠ genericPoint (gluedScheme n)) : IsClosed ({x} : Set (gluedScheme n)) := by
  letI : JacobsonSpace (constantsScheme n) :=
    inferInstanceAs (JacobsonSpace (Spec (.of (LaurentTower.Constants n))))
  letI : JacobsonSpace (gluedScheme n) := LocallyOfFiniteType.jacobsonSpace (equationStructure n)
  rcases reeQuotientNormalizationCharts_covered n x with ⟨P, rfl⟩ | ⟨P, rfl⟩
  · exact dedekindChart_point_isClosed (reeQuotientNormalizationChart n) P hx
  · exact dedekindChart_point_isClosed (reeQuotientInverseNormalizationChart n) P hx

theorem reeFullSource_nongeneric_residueDegree (n : ℕ) (x : gluedScheme n)
    (hx : x ≠ genericPoint (gluedScheme n)) :
    (equationStructure n).residueDegree x = 1 :=
  Ladic.closedPoint_residueDegree_eq_one (equationStructure n) x
    (reeFullSource_nongeneric_isClosed n x hx)

end Ree.RationalEquationField
