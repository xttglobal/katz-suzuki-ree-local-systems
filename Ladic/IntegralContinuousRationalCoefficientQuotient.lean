/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.IntegralRationalCoefficientImageLift
import Ladic.ExtOneInjectivePresentation
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-! The categorical cokernel of the original integral-to-continuous-Qp
coefficient map and its short exact sequence. No torsion or cohomology
vanishing is stipulated. -/
noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
  AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
variable (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]

instance integralRationalCoefficientMap_mono : Mono (integralRationalCoefficientMap X p) := by
  haveI (V : X.ProEtᵒᵖ) : Mono ((integralRationalCoefficientMap X p).hom.app V) :=
    (AddCommGrpCat.mono_iff_injective _).mpr (integralRationalCoefficientMap_app_injective X p V)
  letI : Mono (integralRationalCoefficientMap X p).hom :=
    NatTrans.mono_of_mono_app _
  exact (sheafToPresheaf (ProEt.topology X) Ab.{u+1}).mono_of_mono_map
    (inferInstance : Mono (integralRationalCoefficientMap X p).hom)

def integralContinuousRationalCoefficientQuotient :
    Sheaf (ProEt.topology X) Ab.{u+1} := cokernel (integralRationalCoefficientMap X p)

def integralContinuousRationalCoefficientSequence :
    ShortComplex (Sheaf (ProEt.topology X) Ab.{u+1}) :=
  ShortComplex.mk (integralRationalCoefficientMap X p)
    (cokernel.π (integralRationalCoefficientMap X p))
    (cokernel.condition (integralRationalCoefficientMap X p))

theorem integralContinuousRationalCoefficientSequence_shortExact :
    (integralContinuousRationalCoefficientSequence X p).ShortExact := by
  unfold integralContinuousRationalCoefficientSequence
  exact { exact := ShortComplex.exact_cokernel (integralRationalCoefficientMap X p) }

end Ladic
