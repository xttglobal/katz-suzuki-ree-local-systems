/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalCurveExtension
public import Ree.RationalFunctionFieldMap
public import Ladic.SchemeGenericAutomorphism

@[expose] public noncomputable section

namespace Ree.RationalEquationField

open CategoryTheory AlgebraicGeometry TopologicalSpace

/-- Transport the already constructed rational Galois automorphism to
the generic stalk of the glued model. -/
def genericGaloisAutomorphism (n : ℕ)
    (τ : embeddedField n ≃ₐ[Base n] embeddedField n) :
    (gluedScheme n).functionField ≃+* (gluedScheme n).functionField :=
  ((equationFunctionFieldEquiv n).trans τ.toRingEquiv).trans
    (equationFunctionFieldEquiv n).symm

theorem genericGaloisAutomorphism_fixes_base (n : ℕ)
    (τ : embeddedField n ≃ₐ[Base n] embeddedField n) :
    (genericGaloisAutomorphism n τ).toRingHom.comp (gluedCoverFunctionFieldMap n) =
      gluedCoverFunctionFieldMap n := by
  ext x
  apply (equationFunctionFieldEquiv n).injective
  change equationFunctionFieldEquiv n
      ((equationFunctionFieldEquiv n).symm
        (τ (equationFunctionFieldEquiv n (gluedCoverFunctionFieldMap n x)))) =
    equationFunctionFieldEquiv n (gluedCoverFunctionFieldMap n x)
  rw [RingEquiv.apply_symm_apply, gluedCoverFunctionFieldMap_apply, τ.commutes]

/-- Every rational-base Galois automorphism extends to an automorphism
of the complete model over the glued rational base. -/
theorem rationalGaloisAutomorphism_extends (n : ℕ)
    (τ : embeddedField n ≃ₐ[Base n] embeddedField n) :
    ∃ E : gluedScheme n ≅ gluedScheme n,
      (gluedScheme n).fromSpecStalk (genericPoint (gluedScheme n)) ≫ E.hom =
        (Scheme.Spec.mapIso (genericGaloisAutomorphism n τ).toCommRingCatIso.op).hom ≫
          (gluedScheme n).fromSpecStalk (genericPoint (gluedScheme n)) ∧
      E.hom ≫ gluedCoverMap n = gluedCoverMap n :=
  Ladic.proper_ringEquiv_extends (gluedCoverMap n) (gluedCover_genericPoint n)
    (gluedScheme_stalk_valuationRing n) (genericGaloisAutomorphism n τ)
    (genericGaloisAutomorphism_fixes_base n τ)

theorem borelAutomorphism_extends (n : ℕ) (g : CoordinateBorelGroup n) :
    ∃ E : gluedScheme n ≅ gluedScheme n,
      (gluedScheme n).fromSpecStalk (genericPoint (gluedScheme n)) ≫ E.hom =
        (Scheme.Spec.mapIso
          (genericGaloisAutomorphism n (borelGaloisEquiv n g)).toCommRingCatIso.op).hom ≫
          (gluedScheme n).fromSpecStalk (genericPoint (gluedScheme n)) ∧
      E.hom ≫ gluedCoverMap n = gluedCoverMap n :=
  rationalGaloisAutomorphism_extends n (borelGaloisEquiv n g)

end Ree.RationalEquationField
