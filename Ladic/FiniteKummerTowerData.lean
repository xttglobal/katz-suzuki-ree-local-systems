/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EllAdicFiniteTowerInterface
public import Ladic.KummerSheafExact

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme

structure FiniteKummerTowerData (X : Scheme.{u}) (p : ℕ) where
  tateEquiv : ellAdicFiniteHOneLimit X p ≃+
    additiveTorsionTate (Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup X) 1) p
  finiteEquiv : ∀ r, ellAdicFiniteHOne X p r ≃+
    additiveTorsionSubgroup (Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup X) 1) (p ^ r)
  coordinate : ∀ x r, (tateEquiv x).val r = finiteEquiv r (x.val r)

def FiniteKummerTowerData.transport {X Y : Scheme.{u}} (h : X = Y)
    (p : ℕ) (d : FiniteKummerTowerData X p) : FiniteKummerTowerData Y p := h ▸ d

end Ladic
