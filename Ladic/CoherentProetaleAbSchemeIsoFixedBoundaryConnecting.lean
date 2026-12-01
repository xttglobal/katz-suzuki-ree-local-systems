/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.CoherentProetaleAbSchemeIsoExtMap
import Ladic.ExactFunctorFixedBoundaryConnecting
import Ladic.SheafCohomologyExactSequence

/-! Yoneda boundary compatibility for the integer-source map along a
scheme automorphism. -/
noncomputable section
namespace Ladic
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
variable {X : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem proetaleAbSchemeIsoExtMap_fixedBoundary_connecting
    (e : X ≅ X) (S : ShortComplex (Sheaf (ProEt.topology X) Ab.{u+1}))
    (hS : S.ShortExact) (φ : S ⟶ S.map (proetaleAbPushforward e.hom))
    (n : ℕ) (x : S.X₃.H n)
    (h3 : proetaleAbSchemeIsoExtMap e S.X₃ n x = Sheaf.H.map φ.τ₃ n x) :
    proetaleAbSchemeIsoExtMap e S.X₁ (n+1) (sheafCohomologyBoundary S hS n x) =
      Sheaf.H.map φ.τ₁ (n+1) (sheafCohomologyBoundary S hS n x) :=
  exactFunctorSourceExtTransport_fixedBoundary_connecting
    (proetaleAbPushforward e.hom) (proetaleAbIntegerDirectImageSource e.hom)
    S hS φ n x h3

end Ladic
