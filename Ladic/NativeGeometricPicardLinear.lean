/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeGeometricPicardTorsion
public import Ladic.AdditiveTorsionTateLinear

/-! The additive Tate-system comparison is linear for the canonical p-adic
scalar actions, including its geometric Picard specialization. -/

@[expose] public noncomputable section
universe u v
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme

def proetaleHOneGeometricPicardTateLinearEquiv (X : Scheme.{u}) (p : ℕ) [Fact p.Prime] :
    additiveTorsionTate (Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup X) 1) p ≃ₗ[ℤ_[p]]
      additiveTorsionTate (NativeGeometricPicard X) p :=
  additiveTorsionTateLinearEquiv (proetaleHOneGeometricPicardAddEquiv X) p

end Ladic
