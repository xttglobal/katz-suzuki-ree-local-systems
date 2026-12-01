/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlaneQuotientDegreeSource
import Mathlib.RingTheory.Etale.StandardEtale

/-! A monic equation with invertible derivative at its universal root
gives a finite étale algebra. This criterion applies over the Laurent
coordinate ring and at each stage of the plane presentation. -/
noncomputable section
namespace Suzuki.GrossPlane
open Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {A : Type*} [CommRing A] (f : A[X]) (hm : f.Monic)
    (hd : IsUnit (AdjoinRoot.mk f f.derivative))

include hm hd in
theorem etale_of_unit_derivative : Algebra.Etale A (AdjoinRoot f) := by
  let P : StandardEtalePair A := ⟨f,hm,f.derivative,1,0,1,by simp⟩
  have hx : P.HasMap (AdjoinRoot.root f) := by
    exact ⟨(AdjoinRoot.aeval_eq f).trans AdjoinRoot.mk_self,(AdjoinRoot.aeval_eq f.derivative).symm ▸ hd⟩
  let toRoot := P.lift (AdjoinRoot.root f) hx
  let toPair := AdjoinRoot.liftAlgHom f (Algebra.ofId A P.Ring) P.X P.hasMap_X.1
  let eqv : P.Ring ≃ₐ[A] AdjoinRoot f := AlgEquiv.ofAlgHom toRoot toPair (by
    apply AdjoinRoot.algHom_ext
    simp [toRoot,toPair]) (by
    apply P.hom_ext
    simp [toRoot,toPair])
  exact Algebra.Etale.of_equiv eqv

end Suzuki.GrossPlane
