/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalMarkedFunctionField
public import Ladic.SchemeLocalActionComparison

@[expose] public noncomputable section

namespace Ree.RationalEquationField

open CategoryTheory AlgebraicGeometry TopologicalSpace

def localToGlued (n : ℕ) : localScheme n ⟶ gluedScheme n :=
  localToAffine n ≫ affineToGlued n

theorem markedStalk_fromSpecStalk (n : ℕ) :
    Spec.map (CommRingCat.ofHom (markedStalkEquiv n).toRingHom) ≫
        (gluedScheme n).fromSpecStalk (markedPoint n) = localToGlued n :=
  Ladic.localizedChartStalk_fromSpecStalk
    (R := .of (affineNormalization n)) (A := .of (valuationRing n))
    (Algebra.algebraMapSubmonoid (affineNormalization n) (basePrime n).asIdeal.primeCompl)
    (X := gluedScheme n) (affineToGlued n) (hi := affineToGlued_open n)

/-- The generic-point map, expressed in the constructed equation field. -/
def equationGenericPoint (n : ℕ) : Spec (.of (embeddedField n)) ⟶ gluedScheme n :=
  Spec.map (CommRingCat.ofHom (equationFunctionFieldEquiv n).toRingHom) ≫
    (gluedScheme n).fromSpecStalk (genericPoint (gluedScheme n))

theorem localToGlued_generic (n : ℕ) :
    genericPointMap n ≫ localToGlued n = equationGenericPoint n := by
  have he : CommRingCat.ofHom (markedStalkEquiv n).toRingHom ≫
        CommRingCat.ofHom (algebraMap (valuationRing n) (embeddedField n)) =
      CommRingCat.ofHom (algebraMap ((gluedScheme n).presheaf.stalk (markedPoint n))
        (gluedScheme n).functionField) ≫
          CommRingCat.ofHom (equationFunctionFieldEquiv n).toRingHom := by
    apply CommRingCat.hom_ext
    exact (markedStalk_embedding_comparison n).symm
  exact (congrArg (fun t => genericPointMap n ≫ t)
    (markedStalk_fromSpecStalk n).symm).trans
      (Ladic.specStalkField_comparison (X := gluedScheme n) (markedPoint n)
        (CommRingCat.ofHom (markedStalkEquiv n).toRingHom)
        (CommRingCat.ofHom (equationFunctionFieldEquiv n).toRingHom)
        (CommRingCat.ofHom (algebraMap (valuationRing n) (embeddedField n))) he)

end Ree.RationalEquationField
