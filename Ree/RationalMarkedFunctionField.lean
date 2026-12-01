/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalMarkedPoint
public import Ree.RationalFunctionField
public import Ladic.SchemeStalkFunctionField

@[expose] public noncomputable section

namespace Ree.RationalEquationField

open CategoryTheory AlgebraicGeometry TopologicalSpace

/-- The canonical embedding of the marked stalk into the function field
agrees with the original inclusion of the valuation ring. -/
theorem markedStalk_to_functionField (n : ℕ)
    (z : (gluedScheme n).presheaf.stalk (markedPoint n)) :
    equationFunctionFieldEquiv n
        (algebraMap ((gluedScheme n).presheaf.stalk (markedPoint n))
          (gluedScheme n).functionField z) =
      algebraMap (valuationRing n) (embeddedField n) (markedStalkEquiv n z) := by
  exact Ladic.localizedChartStalk_to_fractionField
    (R := .of (affineNormalization n)) (A := .of (valuationRing n))
    (K := embeddedField n) (X := gluedScheme n)
    (affineToGlued n) (hi := affineToGlued_open n)
    (Algebra.algebraMapSubmonoid (affineNormalization n) (basePrime n).asIdeal.primeCompl) z

theorem markedStalk_embedding_comparison (n : ℕ) :
    (equationFunctionFieldEquiv n).toRingHom.comp
        (algebraMap ((gluedScheme n).presheaf.stalk (markedPoint n))
          (gluedScheme n).functionField) =
      (algebraMap (valuationRing n) (embeddedField n)).comp (markedStalkEquiv n).toRingHom := by
  apply RingHom.ext
  exact markedStalk_to_functionField n

end Ree.RationalEquationField
