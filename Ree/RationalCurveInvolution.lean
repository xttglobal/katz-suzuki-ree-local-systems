/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalConstantAutomorphism
public import Ree.RationalFieldInvolution

@[expose] public noncomputable section

namespace Ree.RationalEquationField

open CategoryTheory AlgebraicGeometry

def curveInvolution (n : ℕ) : gluedScheme n ≅ gluedScheme n :=
  curveConstantAutomorphism n (fieldInvolution n)

theorem curveInvolution_generic (n : ℕ) :
    equationGenericPoint n ≫ (curveInvolution n).hom =
      Spec.map (CommRingCat.ofHom (fieldInvolution n).toRingEquiv.toRingHom) ≫
        equationGenericPoint n :=
  curveConstantAutomorphism_generic n (fieldInvolution n)

theorem curveInvolution_over_constants (n : ℕ) :
    (curveInvolution n).hom ≫ equationStructure n = equationStructure n :=
  curveConstantAutomorphism_over n (fieldInvolution n)

theorem curveInvolution_square (n : ℕ) :
    (curveInvolution n).hom ≫ (curveInvolution n).hom = 𝟙 (gluedScheme n) := by
  apply Ladic.square_of_identifiedGeneric_square (equationGenericIso n)
    (Spec.map (CommRingCat.ofHom (fieldInvolution n).toRingEquiv.toRingHom))
    (curveInvolution n).hom (curveInvolution_generic n)
  have he : CommRingCat.ofHom (fieldInvolution n).toRingEquiv.toRingHom ≫
      CommRingCat.ofHom (fieldInvolution n).toRingEquiv.toRingHom =
        𝟙 (CommRingCat.of (embeddedField n)) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact fieldInvolution_involutive n
  exact (Spec.map_comp _ _).symm.trans
    ((congrArg Spec.map he).trans (Spec.map_id _))

end Ree.RationalEquationField
