/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalCoordinateNormalizationKaehler
public import Ladic.CyclicSchemeDifferentLength
public import Ree.RationalGluedScheme

/-! The original upper quotient's differential length on its complementary
normalization chart equals the different quotient length. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem coordinateInfinityCover_native_different_length (n : ℕ) (P : infinityChart n) :
    Ladic.schemeStalkDifferentialLength (infinityCoverMap n) P =
      Ladic.localizedDifferentLength (infinityBase n) (infinityNormalization n) P.asIdeal :=
  Ladic.cyclicSchemeStalkDifferentLength P
    (coordinateInfinityNormalization_localized_kaehler_length n P.asIdeal)

theorem coordinateInfinityGluedCover_native_different_length (n : ℕ) (P : infinityChart n) :
    Ladic.schemeStalkDifferentialLength (gluedCoverMap n) (infinityToGlued n P) =
      Ladic.localizedDifferentLength (infinityBase n) (infinityNormalization n) P.asIdeal :=
  (Ladic.schemeStalkDifferentialLength_chart (gluedCoverMap n) (infinityCoverMap n)
    (infinityToGlued n) (infinityBaseToGlued n) (infinityToGlued_cover n) P).trans
      (coordinateInfinityCover_native_different_length n P)

end Ree.RationalEquationField
