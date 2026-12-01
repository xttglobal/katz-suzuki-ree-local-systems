/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.UnitDescendedOpenParameterPullback
public import Ladic.AffineLineCoefficientWeaklyEtaleBaseChange

/-! Original specified compact-support descended-input coefficient cohomology
under weakly etale parameter pullback. Both character factors and the
original projective compactification are preserved. No normalized Fourier
rank, lissity or independent Gross comparison follows from this exchange. -/

@[expose] public noncomputable section
namespace Ree
open Polynomial CategoryTheory AlgebraicGeometry Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {A B : Type} [CommRing A] [Nontrivial A] [CharP A 3]
  [CommRing B] [Nontrivial B] [CharP B 3] (φ : A →+* B)
  [WeaklyEtale (Spec.map (CommRingCat.ofHom φ))]
  (ℓ : ℕ) [Fact ℓ.Prime]

def unitDescendedCohomology_parameterPullbackIso (n degree : ℕ) (u : Aˣ) :
    (largeCoefficientPullback (primeCoefficientField 3 ℓ)
      (Spec.map (CommRingCat.ofHom φ))).obj
        ((affineLineCoefficientCohomologyFunctor A (primeCoefficientField 3 ℓ) degree).obj
          (unitDescendedOpenTensorSheaf ℓ n u)) ≅
      (affineLineCoefficientCohomologyFunctor B (primeCoefficientField 3 ℓ) degree).obj
        (unitDescendedOpenTensorSheaf ℓ n (Units.map φ.toMonoidHom u)) :=
  (affineLineCoefficientWeaklyEtaleBaseChangeIso (primeCoefficientField 3 ℓ) φ degree).app
      (unitDescendedOpenTensorSheaf ℓ n u) ≪≫
  (affineLineCoefficientCohomologyFunctor B (primeCoefficientField 3 ℓ) degree).mapIso
    (unitDescendedOpenTensor_parameterPullbackIso φ ℓ n u)

end Ree
